//! The pages of the catalog.
//!
//! `render` turns the display model into files (path and content). All content is
//! static HTML; one small script filters lists, unfolds referenced definitions in place
//! (from content that is already in the page), unfolds unchanged lines of a comparison
//! and moves between changes.
//!
//! The normal view of a statement is Lean's own notation, as written by Lean's pretty
//! printer in the generator. The nested view of its logical structure (`expr`), the
//! source text and the complete form stay available as details.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::expr::{binder_name, last_dot, size, strip_private, Ex};
use crate::html::{escape, escape_into, ident};
use crate::markdown;
use crate::model::{segs_text, Decl, Display, Goal, Item, Key, Listed, Node, OldDecl, PBinder, Reading, Requirement, Seg, Statement};
use crate::sha256::csp_hash;
use crate::textdiff::{self, Row};

pub struct Options {
    /// The name of the project; `None`: not given.
    pub title: Option<String>,
    /// What the project is, in the words of its author.
    pub about_project: Option<String>,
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
    /// The side bar of every page, with `@@R@@` where the path to the root goes.
    side: String,
    title: String,
    /// The page of every listed requirement, in the order of the model.
    paths: Vec<String>,
    by_key: HashMap<Key, usize>,
    /// Requirements that differ from the compared set, and how.
    status: HashMap<Key, &'static str>,
    old_decls: HashMap<&'a str, &'a OldDecl>,
    /// Declarations that differ from the compared set: "changed", "added", "text".
    decl_mark: HashMap<&'a str, &'static str>,
    /// For a declaration, the requirements with a statement that reaches it.
    users: HashMap<&'a str, Vec<usize>>,
    /// ... and those with a statement that names it.
    direct: HashMap<&'a str, BTreeSet<usize>>,
    goal_items: HashMap<&'a str, &'a [Key]>,
}

const STYLE: &str = r##"
:root{--fg:#1f1f1f;--mut:#6a6a6a;--line:#dedede;--bg:#fff;--soft:#f6f6f5;--brand:#1f4e8c;--add:#1a6b33;--addbg:#e5f3e8;--addx:#b5dfc0;--del:#a3261e;--delbg:#fbe9e7;--delx:#f2b8b2;--warn:#8a5300}
*{box-sizing:border-box}
html,body{height:100%}
body{display:flex;flex-direction:column;margin:0;font-family:"Segoe UI","Yu Gothic UI","Hiragino Sans","Noto Sans JP",sans-serif;color:var(--fg);background:var(--bg);line-height:1.65;font-size:15px}
a{color:var(--brand)}
header.top{flex:none;border-bottom:1px solid var(--line);padding:6px 16px;display:flex;flex-wrap:wrap;gap:2px 18px;align-items:baseline}
header.top a{color:var(--fg);text-decoration:none;font-size:14px}
header.top a:hover{text-decoration:underline}
header.top a.on{font-weight:700;border-bottom:2px solid var(--brand)}
header.top .brand{font-weight:700;margin-right:10px;font-size:15px}
header.top .sep{color:var(--line)}
header.top a.sub{color:var(--mut);font-size:13px}
header.top label{margin-left:auto;font-size:12.5px;color:var(--mut);cursor:pointer}
.wrap{flex:1;display:flex;min-height:0}
aside.side{flex:0 0 300px;overflow-y:auto;border-right:1px solid var(--line);padding:10px 8px 40px 12px;font-size:13.5px}
aside.side input.filter{font-size:13.5px;padding:5px 8px;width:100%}
aside.side .opt{display:block;font-size:12.5px;color:var(--mut);margin:4px 0 0}
aside.side .count{margin:2px 0 6px}
aside.side ul{list-style:none;margin:0 0 6px;padding:0}
aside.side li{margin:0}
aside.side:has(#oc:checked) li.sbi:not([data-c]){display:none}
a.sb{display:block;padding:2px 6px;border-left:2px solid transparent;color:var(--fg);text-decoration:none;line-height:1.45}
a.sb:hover{background:var(--soft)}
a.sb.cur{border-left-color:var(--brand);font-weight:700;background:var(--soft)}
a.sb .sid{color:var(--mut);font-size:12.5px;margin-right:2px}
.sbh{font-weight:700;margin:12px 0 2px;font-size:13px;color:var(--mut)}
details.tg{margin:2px 0}
details.tg>summary{font-weight:700;padding:2px 0;font-size:13.5px;color:var(--fg)}
details.tg>summary a{color:var(--fg);text-decoration:none}
details.tg>summary a:hover{text-decoration:underline}
details.tg>summary .tt{font-weight:400;color:var(--mut);font-size:12.5px}
.sbc{color:var(--mut);font-size:12px;margin:5px 0 0 14px}
details.tg ul{margin-left:8px}
main{flex:1;overflow-y:auto;min-width:0}
.page{max-width:1040px;padding:14px 28px 90px}
.bc{font-size:13px;color:var(--mut);margin:0 0 2px}
.bc a{color:var(--mut)}
h1{font-size:24px;margin:6px 0 6px;line-height:1.35}
h1 .rid{color:var(--mut);font-weight:400;margin-right:6px}
h2{font-size:19px;margin:34px 0 8px;padding-bottom:4px;border-bottom:1px solid var(--line)}
h2 .gno,h3 .gno{color:var(--mut);font-weight:400;margin-right:6px}
h3{font-size:16px;margin:22px 0 4px}
h4{font-size:14px;margin:14px 0 2px;color:var(--mut)}
.md,h4.md,h5.md,h6.md{font-size:15px;margin:12px 0 4px}
p{margin:6px 0}
.lead{color:var(--mut);margin:0 0 12px}
.none{color:var(--mut);font-style:italic}
.by{font-size:12px;color:var(--mut);font-weight:400;margin-left:8px}
.mk{display:inline-block;font-size:11.5px;font-weight:700;margin-left:6px;white-space:nowrap}
.mk::before{content:"［"}.mk::after{content:"］"}
.mk.added{color:var(--add)}.mk.removed{color:var(--del)}.mk.changed{color:var(--brand)}.mk.affected,.mk.unconfirmed{color:var(--warn)}
dl.sum{display:grid;grid-template-columns:120px 1fr;gap:4px 14px;margin:10px 0}
dl.sum dt{color:var(--mut);font-size:13px;padding-top:2px}
dl.sum dd{margin:0;min-width:0}
dl.sum dd p{margin:0 0 4px}
dl.sum dd ul{margin:0;padding-left:18px}
ol.gl{margin:0;padding-left:22px}
ol.gl li{margin:1px 0}
ol.gl .pl{font-size:13px;color:var(--mut)}
section.prop{margin:14px 0 22px;padding-left:14px;border-left:2px solid var(--line)}
section.prop:target,section.decl:target,details.dp:target{border-left-color:var(--brand);background:var(--soft)}
section.prop>h3,section.prop>h4{margin-top:0}
.kd{font-size:12px;color:var(--mut);font-weight:400;margin-right:6px}
.st{margin:6px 0;border-top:1px solid var(--line)}
.st>.r{display:flex;border-bottom:1px solid var(--line)}
.st .k{flex:0 0 64px;font-size:12.5px;color:var(--mut);padding:5px 0}
.st .e{flex:1;min-width:0;padding:4px 0}
.lean{font-family:"Cascadia Code","Consolas","Menlo",monospace;font-size:13.5px;white-space:pre-wrap;overflow-wrap:anywhere;display:block}
.lean+.lean{margin-top:2px}
.cjn{font-size:12px;color:var(--mut)}
code,pre,.x,.ln,.bd{font-family:"Cascadia Code","Consolas","Menlo",monospace;font-size:13.5px}
code{background:var(--soft);padding:0 3px;border-radius:3px}
pre{background:var(--soft);border-radius:4px;padding:8px 10px;overflow:auto;white-space:pre-wrap;overflow-wrap:anywhere;margin:6px 0}
pre.full{font-size:12px}
.note{border-left:3px solid var(--line);padding:2px 12px;margin:10px 0;color:var(--mut);font-size:13.5px}
.warn{color:var(--warn)}
.warnbox{border-left:3px solid var(--warn);padding:2px 12px;margin:10px 0}
.warnbox::before{content:"注意 ";font-weight:700;color:var(--warn);font-size:12.5px}
table{border-collapse:collapse;width:100%;margin:8px 0}
th,td{border-bottom:1px solid var(--line);padding:5px 10px 5px 0;text-align:left;vertical-align:top}
th{font-size:12.5px;color:var(--mut);font-weight:400}
td.n{white-space:nowrap}
td p{margin:0}
input.filter{width:100%;max-width:520px;padding:6px 10px;border:1px solid #9a9a9a;border-radius:4px;font-size:15px}
.count{color:var(--mut);font-size:13px;margin-left:8px;font-weight:400}
.chip{font-size:12px;color:var(--mut);margin-right:8px}
.chip.k{font-weight:700}
section.decl{margin:18px 0;padding:0 0 12px 14px;border-left:2px solid var(--line)}
section.decl>header{display:flex;flex-wrap:wrap;gap:4px 8px;align-items:baseline}
section.decl h3{margin:0}
section.decl h3 .ns{color:var(--mut);font-weight:400}
.doc{margin:4px 0 6px}
.doc p{margin:4px 0}
.doc ul,.doc ol{margin:4px 0;padding-left:22px}
.doc li.sub{margin-left:18px}
.stmt{border-top:1px solid var(--line);margin:6px 0}
.row{display:flex;border-bottom:1px solid var(--line)}
.row>.lab{flex:0 0 74px;padding:4px 0;font-size:12.5px;color:var(--mut)}
.row>.val{flex:1;padding:4px 0;min-width:0;overflow-wrap:anywhere}
.row.var.im{color:var(--mut)}
.x,.ln,.bd{white-space:pre-wrap;overflow-wrap:anywhere}
.ind{margin-left:22px;border-left:1px dotted #bbb;padding-left:8px}
.ln.cj{display:flex;gap:6px}.cjb{flex:1;min-width:0}
.kw,.op{font-weight:600}
a.c{color:var(--brand);text-decoration:none}a.c:hover{text-decoration:underline}
.c.un{border-bottom:1px dotted #999}
.vb{color:var(--warn)}
.i,.ns{display:none;color:var(--mut)}
body:has(#sw:checked) .i,body:has(#sw:checked) .ns{display:inline}
.bd.im{color:var(--mut)}
.ltw{margin:6px 0}
.lt{margin:4px 0}
.lt.q,.lt.ex,.lt.imp,.lt.and,.lt.or,.lt.not,.lt.iff,.lt.tel{border-left:2px solid #b5b5b5;padding:2px 0 4px 10px}
.tv,.lp,.lc{margin:4px 0 4px 12px}
.lh{font-size:13px}
.sym{display:inline-block;min-width:22px;font-weight:700}
.lw{font-weight:700}
.lx{color:var(--mut);font-size:12.5px;margin-left:8px}
div.lx{margin:2px 0 0 0}
.lb{margin:4px 0 0 12px}
.ll{font-size:12px;color:var(--mut)}
.li{margin:3px 0;padding-left:10px;border-left:1px solid #ccc}
.lk{font-size:11.5px;color:var(--mut);margin-right:6px}
details{margin:4px 0}
details>summary{cursor:pointer;font-size:13.5px}
details.tech>summary{color:var(--mut)}
details.tech{margin:8px 0}
.defs{font-size:13px;margin:6px 0}
.defs>.ll{margin-right:8px}
.defs>details{display:inline-block;margin:0 12px 0 0;vertical-align:top}
.defs>details[open]{display:block}
details.exp>.slot{margin:4px 0 10px;padding:4px 0 4px 12px;border-left:2px solid var(--line)}
ul.refs{list-style:none;margin:4px 0;padding:0}
ul.names{columns:3 240px;margin:4px 0;padding-left:18px;font-size:13.5px}
ul.plain{margin:4px 0;padding-left:20px}
.meta{font-size:12.5px;color:var(--mut);margin-top:6px}
.meta a,.loc a{color:var(--mut)}
.loc{color:var(--mut);font-size:12.5px}
.body-lab{font-size:12.5px;color:var(--mut);margin-top:8px}
nav.toc{font-size:13.5px}
nav.pn{display:flex;justify-content:space-between;gap:12px;font-size:13px;margin:30px 0 0;padding-top:8px;border-top:1px solid var(--line)}
nav.pn a{text-decoration:none}
nav.pn .next{text-align:right;margin-left:auto}
details.goal{margin:2px 0 2px 4px;padding-left:12px;border-left:1px solid var(--line)}
details.goal>summary{font-size:15px;font-weight:700}
details.goal>summary .gid{color:var(--mut);font-weight:400;margin-right:6px}
details.goal .gb{margin:2px 0 8px 16px}
details.dp{border-bottom:1px solid var(--line);padding:3px 0 3px 8px;border-left:2px solid transparent;margin:0}
details.dp>summary{font-size:14px}
details.dp .in{margin:4px 0 10px 18px;font-size:13.5px}
.path{font-size:13.5px}
.path .ar{color:var(--mut);margin:0 4px}
.dbar{position:sticky;top:0;background:var(--bg);border-bottom:1px solid var(--line);padding:6px 0;margin:0 0 10px;display:flex;flex-wrap:wrap;gap:4px 16px;align-items:center;font-size:13px;z-index:2}
.dbar button,button.cp{font:inherit;font-size:13px;padding:2px 10px;border:1px solid #9a9a9a;border-radius:4px;background:var(--bg);cursor:pointer}
table.df{table-layout:fixed;margin:6px 0 14px;border-top:1px solid var(--line)}
table.df td{border:0;padding:0 6px;font-family:"Cascadia Code","Consolas","Menlo",monospace;font-size:13px;white-space:pre-wrap;overflow-wrap:anywhere;line-height:1.5}
table.df col.cn{width:42px}table.df col.cs{width:16px}
table.rc td{padding:3px 10px 3px 0}
table.rc td.k{width:56px;color:var(--mut);font-size:12.5px}
table.rc td.v{width:64px;font-size:12.5px;white-space:nowrap}
table.rc td.v.ne{font-weight:700}
table.df td.no{width:42px;text-align:right;color:var(--mut);font-size:11.5px;user-select:none}
table.df td.sg{width:16px;padding:0;text-align:center;font-weight:700;user-select:none}
table.df td.del{background:var(--delbg)}
table.df td.add{background:var(--addbg)}
table.df td.sg.del{color:var(--del)}table.df td.sg.add{color:var(--add)}
table.df .dx{font-weight:700;text-decoration:underline}
table.df td.del .dx{background:var(--delx)}
table.df td.add .dx{background:var(--addx)}
table.df td.gap{background:var(--soft)}
table.df tbody.fold{display:none}
table.df tbody.fold.open,body:has(#da:checked) table.df tbody.fold{display:table-row-group}
table.df tbody.fh td{font-family:inherit;font-size:12.5px;color:var(--mut);background:var(--soft);padding:1px 8px}
table.df tbody.fh.gone,body:has(#da:checked) table.df tbody.fh{display:none}
table.df tbody.fh button{font:inherit;color:var(--brand);border:0;background:none;cursor:pointer;padding:0;text-decoration:underline}
table.df tr.hk.at td{box-shadow:inset 0 2px 0 var(--brand)}
table.un{display:none}
body:has(#mu:checked) table.un{display:table}
body:has(#mu:checked) table.sp,body:has(#mu:checked) .dh{display:none}
.dh{display:flex;gap:12px;font-size:12.5px;color:var(--mut)}
.dh>span{flex:1}
ul.kinds{margin:4px 0;padding-left:20px}
textarea.bundle{display:block;width:100%;height:220px;font-family:"Cascadia Code","Consolas","Menlo",monospace;font-size:12.5px;border:1px solid var(--line);border-radius:4px;padding:6px;margin-top:6px}
[hidden]{display:none!important}
@media (max-width:860px){.wrap{flex-direction:column}aside.side{flex:none;max-height:38vh;border-right:0;border-bottom:1px solid var(--line)}.page{padding:12px 14px 80px}}
@media print{html,body{height:auto}body{display:block}aside.side,header.top,.dbar{display:none}main{overflow:visible}}
"##;

const SCRIPT: &str = r##"
(function(){
document.addEventListener('input',function(e){
var t=e.target;if(!t.matches||!t.matches('input[data-filter]'))return;
var terms=t.value.toLowerCase().split(/\s+/).filter(Boolean);
var rows=document.querySelectorAll(t.getAttribute('data-filter'));var n=0;
for(var i=0;i<rows.length;i++){var s=rows[i].getAttribute('data-t')||'';var ok=true;
for(var j=0;j<terms.length;j++){if(s.indexOf(terms[j])<0){ok=false;break;}}
rows[i].hidden=!ok;if(ok)n++;}
var c=document.getElementById(t.getAttribute('data-count'));if(c)c.textContent=String(n);
var side=t.closest?t.closest('aside.side'):null;
if(side&&terms.length){var ds=side.querySelectorAll('details');for(var k=0;k<ds.length;k++)ds[k].open=true;}});
var cur=document.querySelector('aside.side a.cur');
if(cur){var pd=cur.closest('details');while(pd){pd.open=true;pd=pd.parentElement?pd.parentElement.closest('details'):null;}
var sb=document.querySelector('aside.side');var r=cur.getBoundingClientRect(),q=sb.getBoundingClientRect();
if(r.top<q.top||r.bottom>q.bottom)sb.scrollTop+=r.top-q.top-q.height/2;}
function openAt(){var h=location.hash;if(!h||h.length<2)return;var el=null;
try{el=document.getElementById(decodeURIComponent(h.slice(1)));}catch(x){}
var first=el;while(el){if(el.tagName==='DETAILS')el.open=true;el=el.parentElement;}
if(first)first.scrollIntoView();}
openAt();window.addEventListener('hashchange',openAt);
document.addEventListener('toggle',function(e){
var d=e.target;if(!d.matches||!d.matches('details.exp')||!d.open)return;
var slot=d.querySelector('.slot');if(!slot||slot.firstChild)return;
var k=slot.getAttribute('data-k');var src=null;
var t=document.getElementById('t-'+k);
if(t){src=t.content;}else{var el=document.getElementById(k);if(el)src=el.querySelector('.sum');}
if(src){slot.appendChild(src.cloneNode(true));}else{slot.textContent='この定義の内容は、リンク先のページにあります。';}
},true);
var at=-1;
function hunks(){var a=document.querySelectorAll('tr.hk');var out=[];for(var i=0;i<a.length;i++){if(a[i].offsetParent!==null)out.push(a[i]);}return out;}
document.addEventListener('click',function(e){
var t=e.target;if(!t.matches)return;
if(t.matches('button.unf')){var fh=t.closest('tbody');fh.classList.add('gone');if(fh.nextElementSibling)fh.nextElementSibling.classList.add('open');return;}
if(t.matches('button[data-go]')){var hs=hunks();if(!hs.length)return;
var old=document.querySelector('tr.hk.at');if(old){old.classList.remove('at');var p=hs.indexOf(old);if(p>=0)at=p;}
at+=Number(t.getAttribute('data-go'));if(at<0)at=hs.length-1;if(at>=hs.length)at=0;
hs[at].classList.add('at');hs[at].scrollIntoView({block:'center'});
var n=document.getElementById('hkn');if(n)n.textContent=(at+1)+' / '+hs.length;return;}
if(t.matches('button.cp')){var ta=t.parentElement.querySelector('textarea');if(!ta)return;ta.focus();ta.select();
var ok=false;try{ok=document.execCommand('copy');}catch(x){}
var say=function(v){t.textContent=v?'コピーした':'選択した（Ctrl+C でコピー）';};
if(ok){say(true);}else if(navigator.clipboard&&navigator.clipboard.writeText){navigator.clipboard.writeText(ta.value).then(function(){say(true);},function(){say(false);});}else{say(false);}}
});
})();
"##;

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

fn status_ja(s: &str) -> &'static str {
    match s {
        "added" => "追加",
        "removed" => "削除",
        "changed" => "変更",
        "affected" => "影響の可能性",
        "unconfirmed" => "影響未確認",
        _ => "",
    }
}

fn mark(out: &mut String, s: Option<&str>) {
    if let Some(s) = s {
        out.push_str(&format!("<span class=\"mk {}\">{}</span>", s, status_ja(s)));
    }
}

fn item_change_ja(k: &str) -> &'static str {
    match k {
        "title" => "題名",
        "category" => "分類",
        "texts" => "目的・対象の文",
        "attributes" => "属性",
        "notes" => "適用範囲・保証対象外などの注記",
        "guarantees" => "保証の題名・説明",
        "statements" => "命題（要件を述べる Lean 命題の内容、または命題の構成）",
        _ => "その他",
    }
}

/// The file name of the pages about a listed requirement.
fn key_file(k: &Key) -> String {
    format!("{}--{}--{}", ident(&k.0), ident(&k.1), ident(&k.2))
}

fn written(b: &mut String, text: &str) {
    if text.is_empty() {
        b.push_str("<span class=\"none\">記載なし</span>");
    } else {
        escape_into(b, text);
    }
}

/// A line of a comparison, with the characters that differ marked.
fn diff_text(out: &mut String, text: &str, flags: Option<&[bool]>) {
    match flags {
        None => escape_into(out, text),
        Some(f) => {
            let mut open = false;
            let mut buf = String::new();
            for (i, c) in text.chars().enumerate() {
                let on = f.get(i).copied().unwrap_or(false);
                if on != open {
                    escape_into(out, &buf);
                    buf.clear();
                    out.push_str(if on { "<span class=\"dx\">" } else { "</span>" });
                    open = on;
                }
                buf.push(c);
            }
            escape_into(out, &buf);
            if open {
                out.push_str("</span>");
            }
        }
    }
}

/// A variable or premise as plain text, in Lean's notation.
fn binder_text(b: &PBinder) -> String {
    let mut name = String::new();
    binder_name(&mut name, &b.name);
    let ty = segs_text(&b.ty);
    if b.dep || (!b.prop && b.kind != 3) {
        let (open, close) = match b.kind {
            1 => ("{", "}"),
            2 => ("⦃", "⦄"),
            3 => ("[", "]"),
            _ => ("(", ")"),
        };
        format!("{}{} : {}{}", open, name, ty, close)
    } else if b.kind == 3 {
        format!("[{}]", ty)
    } else {
        ty
    }
}

/// The variables, the premises and the conclusion of two statements, side by side, in
/// Lean's notation, each marked as printed the same or not.
fn reading_compare(out: &mut String, old: &Reading, new: &Reading) {
    let part = |r: &Reading, prop: bool| -> Vec<String> { r.binders.iter().filter(|b| b.prop == prop).map(binder_text).collect() };
    let concl = |r: &Reading| -> Vec<String> { r.conclusion.iter().map(segs_text).collect() };
    out.push_str("<p class=\"meta\">Lean の表記で印字した命題の比較（変数は名前で表示）。</p><table class=\"rc\"><thead><tr><th></th><th>比較対象</th><th>現在</th><th>印字</th></tr></thead><tbody>");
    for (label, a, b) in [("対象", part(old, false), part(new, false)), ("前提", part(old, true), part(new, true)), ("結論", concl(old), concl(new))] {
        out.push_str(&format!("<tr><td class=\"k\">{}</td>", label));
        for side in [&a, &b] {
            out.push_str("<td>");
            if side.is_empty() {
                out.push_str("<span class=\"none\">なし</span>");
            }
            for l in side {
                out.push_str("<span class=\"lean\">");
                escape_into(out, l);
                out.push_str("</span>");
            }
            out.push_str("</td>");
        }
        out.push_str(if a == b { "<td class=\"v\">同じ</td></tr>" } else { "<td class=\"v ne\">違う</td></tr>" });
    }
    out.push_str("</tbody></table>");
}

/// Lines of unchanged text shown around a change.
const CONTEXT: usize = 3;

fn split_cell(out: &mut String, n: Option<usize>, lines: &[&str], class: &str, sign: &str, flags: Option<&[bool]>) {
    match n {
        Some(n) => {
            out.push_str(&format!("<td class=\"no\">{}</td><td class=\"sg {}\">{}</td><td class=\"{}\">", n, class, sign, class));
            diff_text(out, lines[n - 1], flags);
            out.push_str("</td>");
        }
        None => out.push_str("<td class=\"no gap\"></td><td class=\"sg gap\"></td><td class=\"gap\"></td>"),
    }
}

fn split_row(out: &mut String, a: &[&str], b: &[&str], r: &Row, first: bool) {
    out.push_str(if first { "<tr class=\"hk\">" } else { "<tr>" });
    match r {
        Row::Same(i, j) => {
            split_cell(out, Some(*i), a, "", "", None);
            split_cell(out, Some(*j), b, "", "", None);
        }
        Row::Changed(i, j) => {
            let (fa, fb) = textdiff::within(a[*i - 1], b[*j - 1]);
            split_cell(out, Some(*i), a, "del", "−", Some(&fa));
            split_cell(out, Some(*j), b, "add", "+", Some(&fb));
        }
        Row::Removed(i) => {
            split_cell(out, Some(*i), a, "del", "−", None);
            split_cell(out, None, b, "", "", None);
        }
        Row::Added(j) => {
            split_cell(out, None, a, "", "", None);
            split_cell(out, Some(*j), b, "add", "+", None);
        }
    }
    out.push_str("</tr>");
}

fn uni_row(out: &mut String, i: Option<usize>, j: Option<usize>, text: &str, class: &str, sign: &str, flags: Option<&[bool]>, first: bool) {
    out.push_str(if first { "<tr class=\"hk\">" } else { "<tr>" });
    let no = |n: Option<usize>| n.map_or(String::new(), |n| n.to_string());
    out.push_str(&format!("<td class=\"no\">{}</td><td class=\"no\">{}</td><td class=\"sg {}\">{}</td><td class=\"{}\">", no(i), no(j), class, sign, class));
    diff_text(out, text, flags);
    out.push_str("</td></tr>");
}

/// The rows of a run, in the side-by-side or in the one-column table.
fn diff_rows(out: &mut String, a: &[&str], b: &[&str], rs: &[Row], split: bool, hunk: bool) {
    if split {
        for (n, r) in rs.iter().enumerate() {
            split_row(out, a, b, r, hunk && n == 0);
        }
        return;
    }
    if !hunk {
        for r in rs {
            if let Row::Same(i, j) = r {
                uni_row(out, Some(*i), Some(*j), a[*i - 1], "", "", None, false);
            }
        }
        return;
    }
    // the lines of the older text of this change, then those of the newer one
    let mut first = true;
    for r in rs {
        match r {
            Row::Changed(i, j) => {
                let (fa, _) = textdiff::within(a[*i - 1], b[*j - 1]);
                uni_row(out, Some(*i), None, a[*i - 1], "del", "−", Some(&fa), first);
                first = false;
            }
            Row::Removed(i) => {
                uni_row(out, Some(*i), None, a[*i - 1], "del", "−", None, first);
                first = false;
            }
            _ => {}
        }
    }
    for r in rs {
        match r {
            Row::Changed(i, j) => {
                let (_, fb) = textdiff::within(a[*i - 1], b[*j - 1]);
                uni_row(out, None, Some(*j), b[*j - 1], "add", "+", Some(&fb), first);
                first = false;
            }
            Row::Added(j) => {
                uni_row(out, None, Some(*j), b[*j - 1], "add", "+", None, first);
                first = false;
            }
            _ => {}
        }
    }
}

/// The comparison of two texts: side by side and as one column (one of them is shown),
/// removed and added lines marked by sign and colour, the characters that differ in a
/// replaced line marked, long runs of unchanged lines folded.
fn text_diff(out: &mut String, old: &str, new: &str, old_lab: &str, new_lab: &str) {
    let a: Vec<&str> = old.lines().collect();
    let b: Vec<&str> = new.lines().collect();
    let rows = textdiff::rows(&a, &b);
    if rows.iter().all(|r| matches!(r, Row::Same(..))) {
        out.push_str("<p class=\"meta\">違いはない。</p>");
        return;
    }
    // runs of unchanged rows and of changed rows
    let mut runs: Vec<(bool, Vec<Row>)> = Vec::new();
    for r in rows {
        let same = matches!(r, Row::Same(..));
        match runs.last_mut() {
            Some(last) if last.0 == same => last.1.push(r),
            _ => runs.push((same, vec![r])),
        }
    }
    for split in [true, false] {
        let cols = if split { 6 } else { 4 };
        if split {
            out.push_str("<div class=\"dh\"><span>");
            escape_into(out, old_lab);
            out.push_str("</span><span>");
            escape_into(out, new_lab);
            out.push_str("</span></div>");
        }
        out.push_str(if split {
            "<table class=\"df sp\"><colgroup><col class=\"cn\"><col class=\"cs\"><col><col class=\"cn\"><col class=\"cs\"><col></colgroup>"
        } else {
            "<table class=\"df un\"><colgroup><col class=\"cn\"><col class=\"cn\"><col class=\"cs\"><col></colgroup>"
        });
        let last = runs.len() - 1;
        for (k, (same, rs)) in runs.iter().enumerate() {
            if !*same {
                out.push_str("<tbody>");
                diff_rows(out, &a, &b, rs, split, true);
                out.push_str("</tbody>");
                continue;
            }
            let head = if k == 0 { 0 } else { CONTEXT.min(rs.len()) };
            let tail = if k == last { 0 } else { CONTEXT.min(rs.len() - head) };
            let hidden = rs.len() - head - tail;
            if hidden < 4 {
                out.push_str("<tbody>");
                diff_rows(out, &a, &b, rs, split, false);
                out.push_str("</tbody>");
            } else {
                if head > 0 {
                    out.push_str("<tbody>");
                    diff_rows(out, &a, &b, &rs[..head], split, false);
                    out.push_str("</tbody>");
                }
                out.push_str(&format!(
                    "<tbody class=\"fh\"><tr><td colspan=\"{}\">変更のない {} 行 <button type=\"button\" class=\"unf\">表示する</button></td></tr></tbody><tbody class=\"fold\">",
                    cols, hidden
                ));
                diff_rows(out, &a, &b, &rs[head..rs.len() - tail], split, false);
                out.push_str("</tbody>");
                if tail > 0 {
                    out.push_str("<tbody>");
                    diff_rows(out, &a, &b, &rs[rs.len() - tail..], split, false);
                    out.push_str("</tbody>");
                }
            }
        }
        out.push_str("</table>");
    }
}

/// The controls of a page with comparisons of texts.
const DIFF_BAR: &str = "<div class=\"dbar\"><label><input type=\"radio\" name=\"dm\" id=\"ms\" checked> 左右に並べる</label><label><input type=\"radio\" name=\"dm\" id=\"mu\"> 1 列にまとめる</label><label><input type=\"checkbox\" id=\"da\"> 変更のない行もすべて表示</label><button type=\"button\" data-go=\"-1\">↑ 前の変更</button><button type=\"button\" data-go=\"1\">↓ 次の変更</button><span id=\"hkn\" class=\"count\"></span></div>";

impl<'a> Ctx<'a> {
    pub fn new(d: &'a Display, opts: &Options) -> Self {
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
        let mut paths = Vec::new();
        let mut by_key: HashMap<Key, usize> = HashMap::new();
        let mut seen: HashMap<Key, usize> = HashMap::new();
        for (i, r) in d.requirements.iter().enumerate() {
            let k = r.item.key();
            let n = seen.entry(k.clone()).or_insert(0);
            // a second requirement with the same key (reported as a problem) gets a page too
            paths.push(if *n == 0 { format!("req/{}.html", key_file(&k)) } else { format!("req/{}--dup{}.html", key_file(&k), n) });
            *n += 1;
            by_key.entry(k).or_insert(i);
        }
        let mut status: HashMap<Key, &'static str> = HashMap::new();
        let mut old_decls = HashMap::new();
        if let Some(df) = &d.diff {
            for x in &df.unconfirmed {
                status.insert(x.clone(), "unconfirmed");
            }
            for x in &df.affected {
                status.insert(x.key.clone(), "affected");
            }
            for x in &df.changed {
                status.insert(x.new.item.key(), "changed");
            }
            for x in &df.added {
                status.insert(x.item.key(), "added");
            }
            for o in &df.old_decls {
                old_decls.entry(o.name.as_str()).or_insert(o);
            }
        }
        let mut decl_mark: HashMap<&'a str, &'static str> = HashMap::new();
        for t in &d.text_changes {
            decl_mark.insert(t.name.as_str(), "text");
        }
        if let Some(c) = &d.decl_changes {
            for n in &c.changed {
                decl_mark.insert(n.as_str(), "changed");
            }
            for n in &c.added {
                decl_mark.insert(n.as_str(), "added");
            }
        }
        let mut users: HashMap<&'a str, Vec<usize>> = HashMap::new();
        let mut direct: HashMap<&'a str, BTreeSet<usize>> = HashMap::new();
        for (i, r) in d.requirements.iter().enumerate() {
            for s in &r.statements {
                if let Some(cl) = &s.closure {
                    for n in cl {
                        let v = users.entry(n.as_str()).or_default();
                        if v.last() != Some(&i) {
                            v.push(i);
                        }
                    }
                }
                if let Some(c) = s.name.as_deref().and_then(|n| decls.get(n)) {
                    for (n, _) in &c.references {
                        direct.entry(n.as_str()).or_default().insert(i);
                    }
                }
            }
        }
        let goal_items = d.goal_items.iter().map(|(g, k)| (g.as_str(), k.as_slice())).collect();
        let title = opts.title.clone().unwrap_or_else(|| "要件カタログ".to_string());
        Ctx { d, decls, locs, suffix, side: String::new(), title, paths, by_key, status, old_decls, decl_mark, users, direct, goal_items }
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
        self.page_at(title, root, "", "", body)
    }

    /// `cur`: the path of the page from the root, if the side bar lists it. `nav`: the
    /// view of the top bar the page belongs to.
    fn page_at(&self, title: &str, root: &str, cur: &str, nav: &str, body: &str) -> String {
        let warn = self.d.diagnostics.len();
        let mut out = String::with_capacity(body.len() + self.side.len() + STYLE.len() + SCRIPT.len() + 2048);
        out.push_str("<!DOCTYPE html>\n<html lang=\"ja\"><head><meta charset=\"utf-8\">\n");
        out.push_str(&format!(
            "<meta http-equiv=\"Content-Security-Policy\" content=\"default-src 'none'; style-src {}; script-src {}; base-uri 'none'; form-action 'none'\">\n",
            csp_hash(STYLE),
            csp_hash(SCRIPT)
        ));
        out.push_str("<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n<meta name=\"referrer\" content=\"no-referrer\">\n<title>");
        escape_into(&mut out, title);
        out.push_str(" — ");
        escape_into(&mut out, &self.title);
        out.push_str(" — Flowtract 要件カタログ</title>\n<style>");
        out.push_str(STYLE);
        out.push_str("</style></head><body>\n<header class=\"top\"><a class=\"brand\" href=\"");
        out.push_str(root);
        out.push_str("index.html\">");
        escape_into(&mut out, &self.title);
        out.push_str("</a>");
        for (href, label, key) in [
            ("index.html", "概要", "index"),
            ("goals.html", "目的", "goals"),
            ("reqs.html", "要件一覧", "reqs"),
            ("deps.html", "定義と依存", "deps"),
            ("diff.html", "差分", "diff"),
        ] {
            out.push_str(&format!("<a{} href=\"{}{}\">{}</a>", if key == nav { " class=\"on\"" } else { "" }, root, href, label));
        }
        out.push_str("<span class=\"sep\">|</span>");
        for (href, label) in [
            ("modules.html", "モジュール".to_string()),
            ("declarations.html", "宣言一覧".to_string()),
            ("diagnostics.html", format!("表示できなかったもの ({})", warn)),
            ("about.html", "読み方".to_string()),
        ] {
            out.push_str(&format!("<a class=\"sub\" href=\"{}{}\">{}</a>", root, href, label));
        }
        out.push_str("<label title=\"入れ子の論理構造などの詳細表示で、暗黙の引数・名前の前半・宇宙レベルを表示する\"><input type=\"checkbox\" id=\"sw\"> 詳細表示の省略部分も表示</label></header>\n<div class=\"wrap\">");
        let side = if cur.is_empty() {
            self.side.clone()
        } else {
            self.side.replace(
                &format!("class=\"sb\" href=\"@@R@@{}\"", escape(cur)),
                &format!("class=\"sb cur\" aria-current=\"page\" href=\"@@R@@{}\"", escape(cur)),
            )
        };
        out.push_str(&side.replace("@@R@@", root));
        out.push_str("<main><div class=\"page\">\n");
        out.push_str(body);
        out.push_str("\n</div></main></div>\n<script>");
        out.push_str(SCRIPT);
        out.push_str("</script></body></html>\n");
        out
    }

    /// Lean's notation of a term: the text as printed, constants leading to their
    /// declarations.
    fn segs(&self, out: &mut String, root: &str, s: &[Seg]) {
        for x in s {
            match x {
                Seg::Text(t) => escape_into(out, t),
                Seg::Const(n, t) => match self.href(root, n) {
                    Some(h) => {
                        out.push_str("<a class=\"c\" href=\"");
                        escape_into(out, &h);
                        out.push_str("\" title=\"");
                        escape_into(out, strip_private(n));
                        out.push_str("\">");
                        escape_into(out, t);
                        out.push_str("</a>");
                    }
                    None => escape_into(out, t),
                },
            }
        }
    }

    /// Variables, premises and conclusion of a statement, in Lean's notation, in the
    /// order they are written.
    fn reading(&self, out: &mut String, root: &str, r: &Reading, var_lab: &str, hyp_lab: &str, concl_lab: &str) {
        out.push_str("<div class=\"st\">");
        let mut i = 0;
        while i < r.binders.len() {
            let prop = r.binders[i].prop;
            out.push_str(&format!("<div class=\"r\"><div class=\"k\">{}</div><div class=\"e\">", if prop { hyp_lab } else { var_lab }));
            while i < r.binders.len() && r.binders[i].prop == prop {
                let b = &r.binders[i];
                out.push_str("<span class=\"lean\">");
                let named = b.dep || (!b.prop && b.kind != 3);
                if named {
                    let (open, close) = match b.kind {
                        1 => ("{", "}"),
                        2 => ("⦃", "⦄"),
                        3 => ("[", "]"),
                        _ => ("(", ")"),
                    };
                    out.push_str(open);
                    binder_name(out, &b.name);
                    out.push_str(" : ");
                    self.segs(out, root, &b.ty);
                    out.push_str(close);
                } else if b.kind == 3 {
                    out.push('[');
                    self.segs(out, root, &b.ty);
                    out.push(']');
                } else {
                    self.segs(out, root, &b.ty);
                }
                out.push_str("</span>");
                i += 1;
            }
            out.push_str("</div></div>");
        }
        if !r.conclusion.is_empty() {
            out.push_str(&format!("<div class=\"r\"><div class=\"k\">{}</div><div class=\"e\">", concl_lab));
            if r.conclusion.len() > 1 {
                out.push_str(&format!("<span class=\"cjn\">次の {} つがすべて成り立つ（∧）</span>", r.conclusion.len()));
            }
            for c in &r.conclusion {
                out.push_str("<span class=\"lean\">");
                self.segs(out, root, c);
                out.push_str("</span>");
            }
            out.push_str("</div></div>");
        }
        out.push_str("</div>");
    }

    /// Whether a declaration states a proposition: a theorem, an axiom, or a definition
    /// whose value is a proposition.
    fn is_statement(d: &Decl) -> bool {
        matches!(d.kind.as_str(), "theorem" | "axiom") || d.pp.as_ref().map_or(false, |p| p.body.is_some())
    }

    /// The normal view of a declaration: Lean's notation of its statement or type.
    fn concise(&self, out: &mut String, d: &Decl, root: &str) {
        let Some(pp) = &d.pp else {
            self.rows(out, d, root, "引数", "前提", "型", false);
            return;
        };
        if matches!(d.kind.as_str(), "theorem" | "axiom") {
            match &pp.statement {
                Some(r) => self.reading(out, root, r, "対象", "前提", "結論"),
                None => out.push_str("<p class=\"meta\">この命題は大きいので、簡潔な表示は作っていない。下の Lean の原文を参照。</p>"),
            }
        } else if let Some(body) = &pp.body {
            if let Some(params) = &pp.params {
                if !params.binders.is_empty() {
                    self.reading(out, root, params, "引数", "引数の前提", "");
                }
            }
            self.reading(out, root, body, "対象", "前提", "結論");
        } else {
            match &pp.signature {
                Some(s) => {
                    out.push_str("<div class=\"st\"><div class=\"r\"><div class=\"k\">型</div><div class=\"e\"><span class=\"lean\">");
                    self.segs(out, root, s);
                    out.push_str("</span></div></div></div>");
                }
                None => out.push_str("<p class=\"meta\">型は大きいので、簡潔な表示は作っていない。下の Lean の原文を参照。</p>"),
            }
        }
    }

    fn source(&self, out: &mut String, d: &Decl, open: bool, label: &str) {
        match (&d.source, &d.lines) {
            (Some(src), lines) => {
                out.push_str(if open { "<details open><summary>" } else { "<details><summary>" });
                out.push_str(label);
                if let Some((a, b)) = lines {
                    out.push_str(&format!(" <span class=\"loc\">{} 行 {}–{}</span>", escape(&d.module), a, b));
                }
                out.push_str("</summary><pre>");
                escape_into(out, src);
                out.push_str("</pre></details>");
            }
            (None, _) if d.external => out.push_str("<div class=\"meta\">カタログの対象外のライブラリの宣言。原文と内容は表示しない（型だけを表示）。</div>"),
            (None, _) if d.parent.is_some() => out.push_str("<div class=\"meta\">Lean が自動生成した宣言。原文はない。</div>"),
            (None, _) => out.push_str("<div class=\"warnbox\">原文を取得できなかった。</div>"),
        }
    }

    /// What is shown of a definition where it is opened in place: documentation comment,
    /// type in Lean's notation, source text.
    fn brief(&self, out: &mut String, d: &Decl, root: &str) {
        out.push_str("<div class=\"sum\"><div class=\"meta\">");
        out.push_str(kind_ja(&d.kind));
        out.push(' ');
        if let Some(h) = self.href(root, &d.name) {
            out.push_str("<a class=\"x\" href=\"");
            escape_into(out, &h);
            out.push_str("\">");
            escape_into(out, strip_private(&d.name));
            out.push_str("</a>");
        }
        out.push_str("</div>");
        match &d.doc {
            Some(doc) => {
                out.push_str("<div class=\"doc\">");
                out.push_str(&self.markdown(root, doc));
                out.push_str("</div>");
            }
            None => out.push_str("<p class=\"none\">説明（docstring）は書かれていない</p>"),
        }
        if d.pp.is_some() {
            self.concise(out, d, root);
            self.source(out, d, !Self::is_statement(d) || d.kind != "theorem", "Lean の原文");
        } else {
            self.statement(out, d, root);
        }
        out.push_str("</div>");
    }

    fn templates(&self, out: &mut String, root: &str, names: &BTreeSet<String>) {
        for name in names {
            if let Some(d) = self.decl(name) {
                out.push_str(&format!("<template id=\"t-{}\">", ident(name)));
                self.brief(out, d, root);
                out.push_str("</template>\n");
            }
        }
    }

    /// The definitions a declaration names, each to be opened in place.
    fn defs_in_place(&self, out: &mut String, d: &Decl, templates: &mut BTreeSet<String>) {
        let mut names: Vec<&str> = Vec::new();
        for (n, found) in &d.references {
            if !*found || n == &d.name {
                continue;
            }
            if let Some(t) = self.decl(n) {
                if !t.external && t.parent.is_none() && matches!(t.kind.as_str(), "definition" | "structure" | "inductive" | "opaque" | "axiom") {
                    names.push(n.as_str());
                }
            }
        }
        if names.is_empty() {
            return;
        }
        out.push_str("<div class=\"defs\"><span class=\"ll\">ここに出てくる定義（その場で開く）</span>");
        for n in names {
            out.push_str("<details class=\"exp\"><summary class=\"x\">");
            escape_into(out, self.split(n).1);
            self.decl_mark(out, n);
            out.push_str(&format!("</summary><div class=\"slot\" data-k=\"{}\"></div></details>", ident(n)));
            templates.insert(n.to_string());
        }
        out.push_str("</div>");
    }

    /// The mark of a declaration that differs from the compared set.
    fn decl_mark(&self, out: &mut String, name: &str) {
        match self.decl_mark.get(name) {
            Some(&"changed") => out.push_str("<span class=\"mk changed\">内容が違う</span>"),
            Some(&"added") => out.push_str("<span class=\"mk added\">追加</span>"),
            Some(&"text") => out.push_str("<span class=\"mk changed\">文言が違う</span>"),
            _ => {}
        }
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
        if !d.external && d.parent.is_none() {
            self.decl_mark(out, &d.name);
            if self.decl_mark.contains_key(d.name.as_str()) && self.decl_mark[d.name.as_str()] != "added" {
                out.push_str(&format!("<a class=\"loc\" href=\"{}diff/decls.html#d-{}\">差分</a>", root, anchor));
            }
        }
        out.push_str("</header>");
        if d.pp.is_some() {
            out.push_str("<div class=\"sum\">");
            if let Some(doc) = &d.doc {
                out.push_str("<div class=\"doc\">");
                out.push_str(&self.markdown(root, doc));
                out.push_str("</div>");
            }
            self.concise(out, d, root);
            self.source(out, d, d.kind != "theorem", "Lean の原文");
            out.push_str("</div>");
        } else {
            self.summary(out, d, root, false);
        }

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
        self.meta(out, d, root);
        out.push_str("</section>\n");
    }

    /// Axioms, complete form, generated declarations and content identity.
    fn meta(&self, out: &mut String, d: &Decl, root: &str) {
        let anchor = ident(&d.name);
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
            out.push_str(&format!("<a href=\"{}mod/{}.full.html#{}\">完全な形式（省略なし）</a> ／ ", root, ident(&d.module), anchor));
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
        out.push_str("</code></div>");
    }

    /// The indexes in the order they are shown: those of the options first.
    fn groups(&self, opts: &Options) -> Vec<(String, String)> {
        let mut groups: Vec<(String, String)> = opts.groups.clone();
        for r in &self.d.requirements {
            if !groups.iter().any(|g| g.0 == r.item.group) {
                groups.push((r.item.group.clone(), r.item.group.clone()));
            }
        }
        groups
    }

    fn group_title(&self, opts: &Options, g: &str) -> String {
        opts.groups.iter().find(|x| x.0 == g).map_or(g.to_string(), |x| x.1.clone())
    }

    fn target_title(&self, name: &str) -> &str {
        self.d.targets.iter().find(|t| t.name == name).map_or("", |t| t.title.as_str())
    }

    fn target_path(name: &str) -> String {
        format!("target/{}.html", ident(name))
    }

    fn status_of(&self, r: &Requirement) -> Option<&'static str> {
        self.status.get(&r.item.key()).copied()
    }

    /// What a requirement is found by: verification target, identifier, title, category
    /// and the names of its statements.
    fn search_text(&self, it: &Item, names: &mut dyn Iterator<Item = &str>) -> String {
        let mut words: Vec<String> = vec![it.target.clone(), self.target_title(&it.target).to_string(), it.id.clone(), it.title.clone(), it.category.clone()];
        for n in names {
            words.push(self.split(n).1.to_string());
        }
        words.join(" ").to_lowercase()
    }

    fn req_search(&self, r: &Requirement) -> String {
        self.search_text(&r.item, &mut r.statements.iter().filter_map(|s| s.name.as_deref()))
    }

    /// A link to the page of a listed requirement: identifier and title.
    fn req_link(&self, b: &mut String, root: &str, i: usize) {
        let r = &self.d.requirements[i];
        b.push_str(&format!("<a href=\"{}", root));
        escape_into(b, &self.paths[i]);
        b.push_str("\">");
        escape_into(b, &r.item.id);
        b.push_str("</a> ");
        escape_into(b, &r.item.title);
        mark(b, self.status_of(r));
    }

    /// The requirements of a part of the side bar, by category; then those only the
    /// compared set has.
    fn side_list(&self, s: &mut String, rows: &[usize], removed: &[&Listed]) {
        let d = self.d;
        let mut cats: Vec<&str> = Vec::new();
        for c in rows.iter().map(|i| d.requirements[*i].item.category.as_str()).chain(removed.iter().map(|l| l.item.category.as_str())) {
            if !cats.contains(&c) {
                cats.push(c);
            }
        }
        for cat in &cats {
            if cats.len() > 1 || !cat.is_empty() {
                s.push_str("<div class=\"sbc\">");
                escape_into(s, if cat.is_empty() { "分類なし" } else { cat });
                s.push_str("</div>");
            }
            s.push_str("<ul>");
            for i in rows.iter().filter(|i| d.requirements[**i].item.category == *cat) {
                let r = &d.requirements[*i];
                s.push_str("<li class=\"sbi\" data-t=\"");
                escape_into(s, &self.req_search(r));
                s.push('"');
                if let Some(st) = self.status_of(r) {
                    s.push_str(&format!(" data-c=\"{}\"", st));
                }
                s.push_str("><a class=\"sb\" href=\"@@R@@");
                escape_into(s, &self.paths[*i]);
                s.push_str("\"><span class=\"sid\">");
                escape_into(s, &r.item.id);
                s.push_str("</span> ");
                escape_into(s, &r.item.title);
                mark(s, self.status_of(r));
                s.push_str("</a></li>");
            }
            for l in removed.iter().filter(|l| l.item.category == *cat) {
                s.push_str("<li class=\"sbi\" data-c=\"removed\" data-t=\"");
                escape_into(s, &self.search_text(&l.item, &mut l.names.iter().map(|n| n.as_str())));
                s.push_str("\"><a class=\"sb\" href=\"@@R@@diff/removed--");
                escape_into(s, &key_file(&l.item.key()));
                s.push_str(".html\"><span class=\"sid\">");
                escape_into(s, &l.item.id);
                s.push_str("</span> ");
                escape_into(s, &l.item.title);
                mark(s, Some("removed"));
                s.push_str("</a></li>");
            }
            s.push_str("</ul>");
        }
    }

    /// The side bar: every index; in it the verification targets, each with its
    /// requirements by category, then the requirements filed under no target.
    fn sidebar(&self, opts: &Options) -> String {
        let d = self.d;
        let mut s = String::new();
        s.push_str("<aside class=\"side\"><input class=\"filter\" type=\"search\" placeholder=\"検索（検証対象・ID・題名・命題名）\" data-filter=\"aside.side li.sbi\" data-count=\"sbn\"><div class=\"count\"><span id=\"sbn\">");
        let removed: Vec<&Listed> = d.diff.as_ref().map_or(Vec::new(), |x| x.removed.iter().collect());
        s.push_str(&(d.requirements.len() + removed.len()).to_string());
        s.push_str("</span> 件</div>");
        if d.compared {
            s.push_str("<label class=\"opt\"><input type=\"checkbox\" id=\"oc\"> 比較対象と違いのあるものだけ</label>");
        }
        s.push_str("<nav>");
        let mut groups = self.groups(opts);
        for l in &removed {
            if !groups.iter().any(|g| g.0 == l.item.group) {
                groups.push((l.item.group.clone(), l.item.group.clone()));
            }
        }
        let filled = groups.iter().filter(|g| d.requirements.iter().any(|r| r.item.group == g.0) || removed.iter().any(|l| l.item.group == g.0)).count();
        let mut first = true;
        for (g, title) in &groups {
            let rows: Vec<usize> = (0..d.requirements.len()).filter(|i| &d.requirements[*i].item.group == g).collect();
            let gone: Vec<&Listed> = removed.iter().copied().filter(|l| &l.item.group == g).collect();
            if rows.is_empty() && gone.is_empty() {
                continue;
            }
            if filled > 1 {
                if first {
                    s.push_str("<div class=\"sbh\">");
                    escape_into(&mut s, title);
                    s.push_str(&format!(" <span class=\"count\">{}</span></div>", rows.len()));
                } else {
                    s.push_str("<details class=\"tg\"><summary>");
                    escape_into(&mut s, title);
                    s.push_str(&format!(" <span class=\"count\">{}</span></summary>", rows.len()));
                }
            }
            // the verification targets of this index, in the order of the project
            let mut targets: Vec<&str> = Vec::new();
            for t in d.targets.iter().map(|t| t.name.as_str()).chain(gone.iter().map(|l| l.item.target.as_str())) {
                if !t.is_empty() && !targets.contains(&t) && (rows.iter().any(|i| d.requirements[*i].item.target == t) || gone.iter().any(|l| l.item.target == t)) {
                    targets.push(t);
                }
            }
            for t in &targets {
                let of: Vec<usize> = rows.iter().copied().filter(|i| d.requirements[*i].item.target == *t).collect();
                let of_gone: Vec<&Listed> = gone.iter().copied().filter(|l| l.item.target == *t).collect();
                s.push_str("<details class=\"tg\" open><summary>");
                if d.targets.iter().any(|x| x.name == *t) {
                    s.push_str("<a href=\"@@R@@");
                    escape_into(&mut s, &Self::target_path(t));
                    s.push_str("\">");
                    escape_into(&mut s, t);
                    s.push_str("</a>");
                } else {
                    escape_into(&mut s, t);
                }
                s.push_str(" <span class=\"tt\">");
                escape_into(&mut s, self.target_title(t));
                s.push_str(&format!("</span> <span class=\"count\">{}</span></summary>", of.len()));
                self.side_list(&mut s, &of, &of_gone);
                s.push_str("</details>");
            }
            let of: Vec<usize> = rows.iter().copied().filter(|i| d.requirements[*i].item.target.is_empty()).collect();
            let of_gone: Vec<&Listed> = gone.iter().copied().filter(|l| l.item.target.is_empty()).collect();
            if !of.is_empty() || !of_gone.is_empty() {
                if targets.is_empty() {
                    self.side_list(&mut s, &of, &of_gone);
                } else {
                    s.push_str(&format!("<details class=\"tg\" open><summary>全般 <span class=\"tt\">検証対象なし</span> <span class=\"count\">{}</span></summary>", of.len()));
                    self.side_list(&mut s, &of, &of_gone);
                    s.push_str("</details>");
                }
            }
            if filled > 1 && !first {
                s.push_str("</details>");
            }
            first = false;
        }
        s.push_str("</nav></aside>");
        s
    }

    /// Counts of the requirements that differ from the compared set, as a sentence.
    fn change_counts(&self, of: &dyn Fn(&Key) -> bool) -> String {
        let Some(df) = &self.d.diff else { return String::new() };
        let mut parts = Vec::new();
        for (n, label) in [
            (df.added.iter().filter(|x| of(&x.item.key())).count(), "追加"),
            (df.removed.iter().filter(|x| of(&x.item.key())).count(), "削除"),
            (df.changed.iter().filter(|x| of(&x.new.item.key())).count(), "変更"),
            (df.affected.iter().filter(|x| of(&x.key)).count(), "影響の可能性"),
            (df.unconfirmed.iter().filter(|x| of(x)).count(), "影響未確認"),
        ] {
            if n > 0 {
                parts.push(format!("{} {}", label, n));
            }
        }
        parts.join("・")
    }

    fn req_table(&self, b: &mut String, root: &str, rows: &[usize], with_target: bool) {
        b.push_str("<table><thead><tr>");
        if with_target {
            b.push_str("<th>検証対象</th>");
        }
        b.push_str("<th>ID</th><th>題名</th><th>分類</th><th>保証（作者の記載）</th></tr></thead><tbody>");
        for i in rows {
            let r = &self.d.requirements[*i];
            b.push_str("<tr class=\"rq\" data-t=\"");
            escape_into(b, &self.req_search(r));
            b.push_str("\">");
            if with_target {
                b.push_str("<td class=\"n\">");
                if r.item.target.is_empty() {
                    b.push_str("<span class=\"none\">全般</span>");
                } else {
                    escape_into(b, &r.item.target);
                }
                b.push_str("</td>");
            }
            b.push_str(&format!("<td class=\"n\"><a href=\"{}", root));
            escape_into(b, &self.paths[*i]);
            b.push_str("\">");
            escape_into(b, &r.item.id);
            b.push_str("</a></td><td>");
            escape_into(b, &r.item.title);
            mark(b, self.status_of(r));
            b.push_str("</td><td>");
            escape_into(b, &r.item.category);
            b.push_str("</td><td>");
            if r.item.parts.is_empty() {
                b.push_str(&format!("<span class=\"none\">保証の単位は書かれていない</span>（索引の定理 {} 件）", r.statements.len()));
            } else {
                for (k, p) in r.item.parts.iter().enumerate() {
                    if k > 0 {
                        b.push_str("<br>");
                    }
                    escape_into(b, &p.title);
                }
            }
            b.push_str("</td></tr>");
        }
        b.push_str("</tbody></table>");
    }

    fn outline_text(&self, p: &crate::model::OutlineProblem) -> String {
        let r = p.reference.clone().unwrap_or_default();
        let rf = if r.0.is_empty() { r.1.clone() } else { format!("{} の {}", r.0, r.1) };
        match p.kind.as_str() {
            "duplicate-item" => format!("同じ索引・検証対象・ID の要件が複数ある: {} / {} / {}", p.group, if p.target.is_empty() { "（検証対象なし）" } else { &p.target }, p.id),
            "duplicate-target" => format!("同じ検証対象の説明が複数ある: {}", p.target),
            "duplicate-goal" => format!("同じ ID の目的が複数ある: {}", p.goal),
            "missing-parent" => format!("目的 {} の親 {} が無い", p.goal, p.parent),
            "not-rooted" => format!("目的 {} は、親をたどっても根に着かない（循環している）", p.goal),
            "missing-requirement" => format!("目的 {} が挙げる要件 {} が、要件の索引に無い", p.goal, rf),
            "ambiguous-requirement" => format!("目的 {} が挙げる要件 {} に当たる要件が複数ある", p.goal, rf),
            "unknown-target" => format!("目的 {} が挙げる検証対象 {} が、プロジェクトに無い", p.goal, p.target),
            k => format!("構造の問題: {}", k),
        }
    }

    /// The overview of the project: what it is, its verification targets, its indexes,
    /// its purposes.
    fn index_page(&self, opts: &Options) -> String {
        let d = self.d;
        let mut b = String::new();
        b.push_str("<h1>");
        escape_into(&mut b, &self.title);
        b.push_str("</h1>");
        match &opts.about_project {
            Some(t) => {
                b.push_str("<p>");
                escape_into(&mut b, t);
                b.push_str("<span class=\"by\">作者の記載</span></p>");
            }
            None => b.push_str("<p class=\"none\">プロジェクトの説明は書かれていない。</p>"),
        }
        b.push_str("<p class=\"note\">Lean の形式仕様から機械的に生成したカタログ。説明文は作者が Lean に書いた文そのままで、AI による解釈や要約は含まない。命題が証明されていることは、要件が妥当であること、必要な要件がそろっていること、目的が達成されていることのいずれも意味しない（<a href=\"about.html\">読み方</a>）。</p>");
        if d.compared {
            let c = self.change_counts(&|_| true);
            b.push_str("<p>比較対象との違い: ");
            b.push_str(if c.is_empty() { "要件に違いはない" } else { &c });
            b.push_str("（<a href=\"diff.html\">差分</a>）</p>");
        }
        if !d.outline.is_empty() {
            b.push_str(&format!("<div class=\"warnbox\">要件の整理（検証対象・目的）に、構造の問題が {} 件ある（<a href=\"goals.html#problems\">一覧</a>）。証明の結果には影響しない。</div>", d.outline.len()));
        }
        if !d.duplicate_targets.is_empty() {
            b.push_str("<div class=\"warnbox\">同じ最終テーブルに複数の要件成果物がある: ");
            escape_into(&mut b, &d.duplicate_targets.join(", "));
            b.push_str("</div>");
        }

        b.push_str("<h2 id=\"targets\">検証対象</h2>");
        if d.targets.is_empty() {
            b.push_str("<p class=\"none\">検証対象（最終テーブル・ビュー）ごとの整理は、このプロジェクトでは定義されていない。要件は下の索引に並ぶ。</p>");
        } else {
            b.push_str("<p class=\"lead\">要件が保証しようとする最終テーブル・ビュー。要件は検証対象ごとに整理されている。</p><table><thead><tr><th>検証対象</th><th>説明（作者の記載）</th><th>要件</th></tr></thead><tbody>");
            for t in &d.targets {
                let n = d.requirements.iter().filter(|r| r.item.target == t.name).count();
                b.push_str("<tr><td class=\"n\"><a href=\"");
                escape_into(&mut b, &Self::target_path(&t.name));
                b.push_str("\">");
                escape_into(&mut b, &t.name);
                b.push_str("</a><br>");
                escape_into(&mut b, &t.title);
                b.push_str("</td><td>");
                if t.described {
                    written(&mut b, &t.about);
                } else {
                    b.push_str("<span class=\"none\">この検証対象の説明は書かれていない（要件が名前を挙げているだけ）</span>");
                }
                b.push_str(&format!("</td><td class=\"n\">{} 件", n));
                let c = self.change_counts(&|k| k.1 == t.name);
                if !c.is_empty() {
                    b.push_str("<br><span class=\"loc\">");
                    b.push_str(&c);
                    b.push_str("</span>");
                }
                b.push_str("</td></tr>");
            }
            b.push_str("</tbody></table>");
            let general: Vec<usize> = (0..d.requirements.len()).filter(|i| d.requirements[*i].item.target.is_empty()).collect();
            b.push_str("<h2 id=\"general\">全般の要件（検証対象なし）</h2>");
            if general.is_empty() {
                b.push_str("<p class=\"none\">検証対象に属さない要件は無い。</p>");
            } else {
                b.push_str("<p class=\"lead\">特定の最終テーブルに属さない要件。</p>");
                self.req_table(&mut b, "", &general, false);
            }
        }

        b.push_str("<h2 id=\"indexes\">要件の索引</h2><table><thead><tr><th>索引</th><th>要件</th></tr></thead><tbody>");
        for (g, title) in self.groups(opts) {
            let n = d.requirements.iter().filter(|r| r.item.group == g).count();
            if n == 0 {
                continue;
            }
            b.push_str(&format!("<tr><td><a href=\"reqs.html#g-{}\">", ident(&g)));
            escape_into(&mut b, &title);
            b.push_str(&format!("</a></td><td class=\"n\">{} 件", n));
            let c = self.change_counts(&|k| k.0 == g);
            if !c.is_empty() {
                b.push_str(" <span class=\"loc\">");
                b.push_str(&c);
                b.push_str("</span>");
            }
            b.push_str("</td></tr>");
        }
        b.push_str("</tbody></table>");

        b.push_str("<h2 id=\"goals\">目的</h2>");
        if d.goals.is_empty() {
            b.push_str("<p class=\"none\">目的と目標のツリーは、このプロジェクトでは定義されていない（任意）。要件は、検証対象と索引から読める。</p>");
        } else {
            b.push_str("<p class=\"lead\">要件が何のためにあるかを、作者が書いたもの。全体は<a href=\"goals.html\">目的のページ</a>にある。</p><ul class=\"plain\">");
            for g in d.goals.iter().filter(|g| g.parent.is_empty()) {
                b.push_str(&format!("<li><a href=\"goals.html#g-{}\">", ident(&g.id)));
                escape_into(&mut b, &g.id);
                b.push_str("</a> ");
                escape_into(&mut b, &g.title);
                b.push_str("</li>");
            }
            b.push_str("</ul>");
        }

        let own: Vec<&Decl> = d.modules.iter().flat_map(|m| m.decls.iter()).collect();
        let written_n = own.iter().filter(|c| c.parent.is_none()).count();
        let theorems = own.iter().filter(|c| c.parent.is_none() && c.kind == "theorem").count();
        b.push_str(&format!(
            "<h2>このカタログの内容</h2><p class=\"meta\">要件 {} 件 ／ <a href=\"modules.html\">モジュール</a> {} ／ 人が書いた<a href=\"declarations.html\">宣言</a> {}（うち定理 {}）／ Lean が生成した宣言 {} ／ 外部ライブラリの宣言 {} ／ <a href=\"diagnostics.html\">表示できなかったもの</a> {} 件</p>",
            d.requirements.len(),
            d.modules.len(),
            written_n,
            theorems,
            own.len() - written_n,
            d.unplaced.iter().filter(|c| c.external).count(),
            d.diagnostics.len()
        ));
        self.page_at("概要", "", "", "index", &b)
    }

    /// Every listed requirement, by index.
    fn reqs_page(&self, opts: &Options) -> String {
        let d = self.d;
        let mut b = String::from("<h1>要件一覧</h1><p class=\"lead\">すべての索引の、すべての要件。検証対象・ID・題名・分類・命題名で絞り込める。</p>");
        b.push_str("<input class=\"filter\" type=\"search\" placeholder=\"絞り込み（空白区切りで AND）\" data-filter=\"tr.rq\" data-count=\"rqn\"><span class=\"count\"><span id=\"rqn\">");
        b.push_str(&d.requirements.len().to_string());
        b.push_str("</span> 件</span>");
        let any_target = d.requirements.iter().any(|r| !r.item.target.is_empty());
        for (g, title) in self.groups(opts) {
            let rows: Vec<usize> = (0..d.requirements.len()).filter(|i| d.requirements[*i].item.group == g).collect();
            if rows.is_empty() {
                continue;
            }
            b.push_str(&format!("<h2 id=\"g-{}\">", ident(&g)));
            escape_into(&mut b, &title);
            b.push_str(&format!(" <span class=\"count\">{} 件</span></h2>", rows.len()));
            self.req_table(&mut b, "", &rows, any_target);
        }
        self.page_at("要件一覧", "", "", "reqs", &b)
    }

    /// The goals that refer to a listed requirement.
    fn goals_of(&self, key: &Key) -> Vec<&'a Goal> {
        self.d.goals.iter().filter(|g| self.goal_items.get(g.id.as_str()).map_or(false, |ks| ks.contains(key))).collect()
    }

    /// The definitions the requirements of several verification targets reach.
    fn shared_with(&self, name: &str) -> BTreeSet<&'a str> {
        self.users.get(name).map_or(BTreeSet::new(), |v| v.iter().map(|i| self.d.requirements[*i].item.target.as_str()).filter(|t| !t.is_empty()).collect())
    }

    /// Whether a declaration is listed on the page of definitions and dependencies.
    fn is_def(&self, c: &Decl) -> bool {
        !c.external && c.parent.is_none() && !matches!(c.kind.as_str(), "theorem" | "constructor") && self.users.contains_key(c.name.as_str())
    }

    fn target_page(&self, t: &crate::model::Target) -> String {
        let d = self.d;
        let root = "../";
        let mut b = String::new();
        b.push_str("<p class=\"bc\"><a href=\"../index.html\">");
        escape_into(&mut b, &self.title);
        b.push_str("</a> › 検証対象</p><h1><span class=\"rid x\">");
        escape_into(&mut b, &t.name);
        b.push_str("</span> ");
        escape_into(&mut b, &t.title);
        b.push_str("</h1>");
        if t.described {
            b.push_str("<p>");
            written(&mut b, &t.about);
            b.push_str("<span class=\"by\">作者の記載</span></p>");
        } else {
            b.push_str("<p class=\"none\">この検証対象の説明は書かれていない（要件が名前を挙げているだけ）。</p>");
        }
        let rows: Vec<usize> = (0..d.requirements.len()).filter(|i| d.requirements[*i].item.target == t.name).collect();
        if d.compared {
            let c = self.change_counts(&|k| k.1 == t.name);
            b.push_str("<p>比較対象との違い: ");
            b.push_str(if c.is_empty() { "この検証対象の要件に違いはない" } else { &c });
            b.push_str("（<a href=\"../diff.html\">差分</a>）</p>");
        }
        b.push_str(&format!("<h2>要件 <span class=\"count\">{} 件</span></h2>", rows.len()));
        if rows.is_empty() {
            b.push_str("<p class=\"none\">この検証対象に要件は無い。</p>");
        } else {
            self.req_table(&mut b, root, &rows, false);
        }
        if let Some(df) = &d.diff {
            let gone: Vec<&Listed> = df.removed.iter().filter(|l| l.item.target == t.name).collect();
            if !gone.is_empty() {
                b.push_str("<p>比較対象にだけある要件（削除）: ");
                for (k, l) in gone.iter().enumerate() {
                    if k > 0 {
                        b.push_str("、");
                    }
                    b.push_str("<a href=\"../diff/removed--");
                    escape_into(&mut b, &key_file(&l.item.key()));
                    b.push_str(".html\">");
                    escape_into(&mut b, &l.item.id);
                    b.push_str("</a> ");
                    escape_into(&mut b, &l.item.title);
                }
                b.push_str("</p>");
            }
        }

        b.push_str("<h2>関連する目的</h2>");
        let mut goals: Vec<&Goal> = Vec::new();
        for g in &d.goals {
            let by_req = self.goal_items.get(g.id.as_str()).map_or(false, |ks| ks.iter().any(|k| k.1 == t.name));
            if by_req || g.targets.contains(&t.name) {
                goals.push(g);
            }
        }
        if d.goals.is_empty() {
            b.push_str("<p class=\"none\">目的のツリーは定義されていない。</p>");
        } else if goals.is_empty() {
            b.push_str("<p class=\"none\">この検証対象、またはその要件を挙げている目的は無い。</p>");
        } else {
            b.push_str("<ul class=\"plain\">");
            for g in goals {
                b.push_str(&format!("<li><a href=\"../goals.html#g-{}\">", ident(&g.id)));
                escape_into(&mut b, &g.id);
                b.push_str("</a> ");
                escape_into(&mut b, &g.title);
                b.push_str("</li>");
            }
            b.push_str("</ul>");
        }

        b.push_str("<h2>他の検証対象と共有する定義</h2><p class=\"lead\">この検証対象の要件と、他の検証対象の要件の両方が（直接または推移的に）依存する定義。共有する定義の変更は、複数の検証対象に影響しうる。</p>");
        let mut shared: Vec<(&Decl, BTreeSet<&str>)> = Vec::new();
        for c in d.modules.iter().flat_map(|m| m.decls.iter()) {
            if self.is_def(c) {
                let ts = self.shared_with(&c.name);
                if ts.len() > 1 && ts.contains(t.name.as_str()) {
                    shared.push((c, ts));
                }
            }
        }
        shared.sort_by_key(|x| strip_private(&x.0.name).to_string());
        if shared.is_empty() {
            b.push_str("<p class=\"none\">該当する定義は無い。</p>");
        } else {
            b.push_str("<table><thead><tr><th>定義</th><th>説明（docstring の最初の行）</th><th>共有する検証対象</th></tr></thead><tbody>");
            for (c, ts) in shared {
                b.push_str(&format!("<tr><td class=\"x\"><a href=\"../deps.html#d-{}\">", ident(&c.name)));
                escape_into(&mut b, self.split(&c.name).1);
                b.push_str("</a>");
                self.decl_mark(&mut b, &c.name);
                b.push_str("</td><td>");
                escape_into(&mut b, &c.doc.as_deref().map(first_line).unwrap_or_default());
                b.push_str("</td><td>");
                let others: Vec<&str> = ts.into_iter().filter(|x| *x != t.name).collect();
                escape_into(&mut b, &others.join("、"));
                b.push_str("</td></tr>");
            }
            b.push_str("</tbody></table>");
        }
        self.page_at(&t.name, root, "", "index", &b)
    }

    /// The requirements a goal refers to, as a list of links.
    fn goal_reqs(&self, b: &mut String, g: &Goal) {
        let keys = self.goal_items.get(g.id.as_str()).copied().unwrap_or(&[]);
        if g.requirements.is_empty() {
            return;
        }
        b.push_str("<ul class=\"plain\">");
        for (target, id) in &g.requirements {
            b.push_str("<li>");
            let hits: Vec<&Key> = keys.iter().filter(|k| &k.1 == target && &k.2 == id).collect();
            if hits.is_empty() {
                b.push_str("<span class=\"warn\">");
                escape_into(b, &format!("{} {}", target, id));
                b.push_str(" — 要件の索引に無い</span>");
            }
            for k in hits {
                if !target.is_empty() {
                    b.push_str("<span class=\"loc\">");
                    escape_into(b, target);
                    b.push_str("</span> ");
                }
                match self.by_key.get(k) {
                    Some(i) => self.req_link(b, "", *i),
                    None => escape_into(b, id),
                }
            }
            b.push_str("</li>");
        }
        b.push_str("</ul>");
    }

    fn goal_node(&self, b: &mut String, g: &'a Goal, children: &HashMap<&str, Vec<&'a Goal>>, seen: &mut BTreeSet<&'a str>) {
        if !seen.insert(g.id.as_str()) {
            return;
        }
        b.push_str(&format!("<details class=\"goal\" open id=\"g-{}\"><summary><span class=\"gid\">", ident(&g.id)));
        escape_into(b, &g.id);
        b.push_str("</span>");
        escape_into(b, &g.title);
        if let Some(df) = &self.d.diff {
            if df.goals_added.iter().any(|x| x.id == g.id) {
                // the same identifier on both sides: its text or its links differ
                mark(b, Some(if df.goals_removed.iter().any(|x| x.id == g.id) { "changed" } else { "added" }));
            }
        }
        b.push_str("</summary><div class=\"gb\">");
        if !g.about.is_empty() {
            b.push_str("<p>");
            escape_into(b, &g.about);
            b.push_str("</p>");
        }
        if !g.targets.is_empty() {
            b.push_str("<p class=\"meta\">関連する検証対象: ");
            for (k, t) in g.targets.iter().enumerate() {
                if k > 0 {
                    b.push_str("、");
                }
                if self.d.targets.iter().any(|x| &x.name == t) {
                    b.push_str("<a href=\"");
                    escape_into(b, &Self::target_path(t));
                    b.push_str("\">");
                    escape_into(b, t);
                    b.push_str("</a>");
                } else {
                    escape_into(b, t);
                }
            }
            b.push_str("</p>");
        }
        self.goal_reqs(b, g);
        if self.d.bare_goals.contains(&g.id) {
            b.push_str("<p class=\"none\">この目的には、要件も下位の目的も挙げられていない。</p>");
        }
        b.push_str("</div>");
        if let Some(cs) = children.get(g.id.as_str()) {
            for c in cs {
                self.goal_node(b, c, children, seen);
            }
        }
        b.push_str("</details>");
    }

    /// The purposes and goals as a tree, with the requirements each refers to.
    fn goals_page(&self) -> String {
        let d = self.d;
        let mut b = String::from("<h1>目的</h1>");
        if d.goals.is_empty() {
            b.push_str("<p class=\"note\">目的と目標のツリーは、このプロジェクトでは<strong>定義されていない</strong>。定義は任意であり、無くても要件は検証対象と索引から読める。</p>");
        } else {
            b.push_str("<p class=\"lead\">要件が何のためにあるかを、作者が Lean に書いたもの。目的 → 目標 → 要件の順にたどれる。</p><p class=\"note\">この木は、要件を読むための整理である。Lean 命題の依存関係でも、データの流れでもない。命題が証明されていることは、目的が達成されたこと、目標に必要な要件がそろっていることを意味しない。必要な要件が漏れていないかは、人が判断する。</p>");
            let mut children: HashMap<&str, Vec<&Goal>> = HashMap::new();
            for g in &d.goals {
                if !g.parent.is_empty() {
                    children.entry(g.parent.as_str()).or_default().push(g);
                }
            }
            let mut seen = BTreeSet::new();
            for g in d.goals.iter().filter(|g| g.parent.is_empty()) {
                self.goal_node(&mut b, g, &children, &mut seen);
            }
            let rest: Vec<&Goal> = d.goals.iter().filter(|g| !seen.contains(g.id.as_str())).collect();
            if !rest.is_empty() {
                b.push_str("<h2>木に入らない目的</h2><p class=\"lead\">親が無い、または親をたどると循環する目的。</p>");
                for g in rest {
                    self.goal_node(&mut b, g, &HashMap::new(), &mut seen);
                }
            }
            b.push_str("<h2 id=\"unlinked\">どの目的にも挙げられていない要件</h2>");
            if d.unlinked.is_empty() {
                b.push_str("<p class=\"none\">無い。</p>");
            } else {
                b.push_str("<p class=\"lead\">目的との関連が書かれていない要件。関連づけるべきかどうかは、人が判断する。</p><ul class=\"plain\">");
                for k in &d.unlinked {
                    b.push_str("<li>");
                    if !k.1.is_empty() {
                        b.push_str("<span class=\"loc\">");
                        escape_into(&mut b, &k.1);
                        b.push_str("</span> ");
                    }
                    match self.by_key.get(k) {
                        Some(i) => self.req_link(&mut b, "", *i),
                        None => escape_into(&mut b, &k.2),
                    }
                    b.push_str("</li>");
                }
                b.push_str("</ul>");
            }
            b.push_str("<h2 id=\"bare\">要件が挙げられていない目的</h2>");
            if d.bare_goals.is_empty() {
                b.push_str("<p class=\"none\">無い。</p>");
            } else {
                b.push_str("<p class=\"lead\">要件も下位の目的も無い目的。要件がまだ書かれていない可能性がある。</p><ul class=\"plain\">");
                for id in &d.bare_goals {
                    b.push_str(&format!("<li><a href=\"#g-{}\">", ident(id)));
                    escape_into(&mut b, id);
                    b.push_str("</a> ");
                    if let Some(g) = d.goals.iter().find(|g| &g.id == id) {
                        escape_into(&mut b, &g.title);
                    }
                    b.push_str("</li>");
                }
                b.push_str("</ul>");
            }
        }
        b.push_str("<h2 id=\"problems\">構造の問題</h2>");
        if d.outline.is_empty() {
            b.push_str("<p class=\"none\">検出されていない（ID の重複、存在しない参照、循環）。</p>");
        } else {
            b.push_str("<p class=\"lead\">機械的に検出した、整理の構造の問題。証明の結果には影響しない。</p><ul class=\"plain\">");
            for p in &d.outline {
                b.push_str("<li class=\"warn\">");
                escape_into(&mut b, &self.outline_text(p));
                b.push_str("</li>");
            }
            b.push_str("</ul>");
        }
        if let Some(df) = &d.diff {
            b.push_str("<h2 id=\"changes\">比較対象との違い</h2>");
            if df.goals_added.is_empty() && df.goals_removed.is_empty() && df.links.is_empty() {
                b.push_str("<p class=\"none\">目的と、目的と要件の関連に違いはない。</p>");
            } else {
                b.push_str("<p>目的の追加・削除・変更と、要件との関連の変化は、<a href=\"diff.html#goals\">差分のページ</a>にある。</p>");
            }
        }
        self.page_at("目的", "", "", "goals", &b)
    }

    /// The requirements of a list, by verification target, as links.
    fn req_refs(&self, b: &mut String, root: &str, rows: &[usize]) {
        let mut by: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        for i in rows {
            by.entry(self.d.requirements[*i].item.target.as_str()).or_default().push(*i);
        }
        b.push_str("<ul class=\"plain\">");
        for (t, list) in by {
            b.push_str("<li>");
            if !t.is_empty() {
                b.push_str("<span class=\"loc\">");
                escape_into(b, t);
                b.push_str("</span> ");
            }
            for (k, i) in list.iter().enumerate() {
                if k > 0 {
                    b.push_str("、");
                }
                let r = &self.d.requirements[*i];
                b.push_str(&format!("<a href=\"{}", root));
                escape_into(b, &self.paths[*i]);
                b.push_str("\" title=\"");
                escape_into(b, &r.item.title);
                b.push_str("\">");
                escape_into(b, &r.item.id);
                b.push_str("</a>");
            }
            b.push_str("</li>");
        }
        b.push_str("</ul>");
    }

    /// Definitions and what depends on them: for each definition the requirements that
    /// name it, those that reach it, what it names and what names it.
    fn deps_page(&self) -> String {
        let d = self.d;
        let mut list: Vec<&Decl> = d.modules.iter().flat_map(|m| m.decls.iter()).filter(|c| self.is_def(c)).collect();
        list.sort_by_key(|c| strip_private(&c.name).to_string());
        let mut b = String::from("<h1>定義と依存</h1><p class=\"lead\">要件の命題が（直接または推移的に）依存する定義。定義を開くと、それに依存する要件と、前後の定義が見える。</p><p class=\"note\">ここでの依存は、Lean 命題が定義を参照しているという関係である。目的のツリーとも、データの流れとも別のもの。依存していることは、定義の変更が要件の意味を変えることの証明ではない。</p>");
        let unknown: Vec<usize> = (0..d.requirements.len()).filter(|i| d.requirements[*i].statements.iter().any(|s| s.closure.is_none())).collect();
        if !unknown.is_empty() {
            b.push_str(&format!("<div class=\"warnbox\">依存関係を確定できない命題を持つ要件が {} 件ある。それらは下の一覧に<strong>現れないことがある</strong>（依存なしではない）。", unknown.len()));
            self.req_refs(&mut b, "", &unknown);
            b.push_str("</div>");
        }
        b.push_str("<input class=\"filter\" type=\"search\" placeholder=\"定義名・説明で絞り込み\" data-filter=\"details.dp\" data-count=\"dpn\"><span class=\"count\"><span id=\"dpn\">");
        b.push_str(&list.len().to_string());
        b.push_str("</span> 件</span>");
        let many = d.targets.len() > 1;
        for c in list {
            let users = &self.users[c.name.as_str()];
            let none = BTreeSet::new();
            let direct = self.direct.get(c.name.as_str()).unwrap_or(&none);
            let doc = c.doc.as_deref().map(first_line).unwrap_or_default();
            b.push_str(&format!("<details class=\"dp\" id=\"d-{}\" data-t=\"", ident(&c.name)));
            escape_into(&mut b, &format!("{} {}", strip_private(&c.name), doc).to_lowercase());
            b.push_str("\"><summary><span class=\"x\">");
            escape_into(&mut b, strip_private(&c.name));
            b.push_str("</span>");
            self.decl_mark(&mut b, &c.name);
            b.push_str(&format!(" <span class=\"loc\">{}・要件 {} 件", kind_ja(&c.kind), users.len()));
            if many {
                b.push_str(&format!("・検証対象 {}", self.shared_with(&c.name).len()));
            }
            if !doc.is_empty() {
                b.push_str(" — ");
                escape_into(&mut b, &doc);
            }
            b.push_str("</span></summary><div class=\"in\">");
            if let Some(h) = self.href("", &c.name) {
                b.push_str("<p><a href=\"");
                escape_into(&mut b, &h);
                b.push_str("\">定義の内容（モジュールのページ）</a></p>");
            }
            let dir: Vec<usize> = users.iter().copied().filter(|i| direct.contains(i)).collect();
            let ind: Vec<usize> = users.iter().copied().filter(|i| !direct.contains(i)).collect();
            b.push_str(&format!("<div class=\"ll\">命題がこの定義を直接参照する要件（{} 件）</div>", dir.len()));
            if !dir.is_empty() {
                self.req_refs(&mut b, "", &dir);
            }
            b.push_str(&format!("<div class=\"ll\">他の定義を通じて依存する要件（{} 件）</div>", ind.len()));
            if !ind.is_empty() {
                self.req_refs(&mut b, "", &ind);
            }
            let link = |b: &mut String, n: &str| {
                let listed = self.decl(n).map_or(false, |t| self.is_def(t));
                let href = if listed { Some(format!("#d-{}", ident(n))) } else { self.href("", n) };
                match href {
                    Some(h) => {
                        b.push_str("<a class=\"x\" href=\"");
                        escape_into(b, &h);
                        b.push_str("\">");
                        escape_into(b, strip_private(n));
                        b.push_str("</a>");
                    }
                    None => escape_into(b, strip_private(n)),
                }
            };
            let refs: Vec<&str> = c.references.iter().map(|r| r.0.as_str()).filter(|n| self.decl(n).map_or(false, |t| !t.external && t.parent.is_none())).collect();
            b.push_str(&format!("<div class=\"ll\">この定義が参照する定義（{} 件。外部ライブラリと生成された宣言を除く）</div><p>", refs.len()));
            for (k, n) in refs.iter().enumerate() {
                if k > 0 {
                    b.push_str("、");
                }
                link(&mut b, n);
            }
            let by: Vec<&str> = c.used_by.iter().map(|n| n.as_str()).filter(|n| self.decl(n).map_or(false, |t| !t.external && t.parent.is_none())).collect();
            b.push_str(&format!("</p><div class=\"ll\">この定義を参照する宣言（{} 件）</div><p>", by.len()));
            for (k, n) in by.iter().enumerate() {
                if k > 0 {
                    b.push_str("、");
                }
                link(&mut b, n);
            }
            b.push_str("</p>");
            if !c.dependencies_available {
                b.push_str("<p class=\"warn\">この定義の参照先の一部は抽出されていない。依存関係は確定できない（依存なしではない）。</p>");
            }
            b.push_str("</div></details>");
        }
        self.page_at("定義と依存", "", "", "deps", &b)
    }

    fn title_of(&self, out: &mut String, d: &Decl) {
        out.push_str("<h3 class=\"x\">");
        escape_into(out, strip_private(&d.name));
        out.push_str("</h3>");
    }

    /// The statement of a theorem as the tree of its logical structure; the type of
    /// anything else as rows of arguments and result.
    fn statement(&self, out: &mut String, d: &Decl, root: &str) {
        if matches!(d.kind.as_str(), "theorem" | "axiom") {
            let mut ex = Ex::new(self, root);
            out.push_str("<div class=\"ltw\">");
            ex.tree(out, &d.signature);
            out.push_str("</div>");
        } else {
            self.rows(out, d, root, "引数", "前提", "型", false);
        }
    }

    /// Leading variables, premises and the rest of the signature, as rows.
    fn rows(&self, out: &mut String, d: &Decl, root: &str, var_lab: &str, hyp_lab: &str, concl_lab: &str, is_prop: bool) {
        let mut ex = Ex::new(self, root);
        let mut cur = &d.signature;
        out.push_str("<div class=\"stmt\">");
        for _ in 0..d.leading {
            match cur {
                Node::All { x, k, prop, ty, body } => {
                    if *prop {
                        out.push_str(&format!("<div class=\"row hyp\"><div class=\"lab\">{}</div><div class=\"val x\"><span class=\"v\">", hyp_lab));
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
                    out.push_str(&format!("<div class=\"row hyp\"><div class=\"lab\">{}</div><div class=\"val x\">", hyp_lab));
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

    /// The label of an attribute or of a list of remarks: the documentation comment of
    /// the field it is written in, if there is one, else the name of the field.
    fn field_label(&self, key: &str) -> String {
        if let Some(doc) = self.decl(key).and_then(|d| d.doc.as_ref()) {
            let l = first_line(doc);
            if !l.is_empty() {
                return l;
            }
        }
        match last_dot(key) {
            Some(i) => key[i + 1..].to_string(),
            None => key.to_string(),
        }
    }

    /// A value of an attribute: the name written, and the documentation comment of the
    /// declaration it names (an enumeration value), if any.
    fn attr_value(&self, v: &str) -> (String, Option<&'a str>) {
        match self.decl(v) {
            Some(d) => (self.split(v).1.to_string(), d.doc.as_deref()),
            None => (v.to_string(), None),
        }
    }

    /// What the author wrote about a listed requirement, as plain text: one field per
    /// line. `name`: the name of the declaration of a statement.
    fn item_text(&self, it: &Item, name: &dyn Fn(&str) -> String) -> String {
        let mut t = String::new();
        let mut line = |label: &str, text: &str| {
            t.push_str(label);
            t.push_str(": ");
            t.push_str(if text.is_empty() { "（記載なし）" } else { text });
            t.push('\n');
        };
        line("ID", &it.id);
        line("検証対象", &it.target);
        line("題名", &it.title);
        line("分類", &it.category);
        line("目的", &it.purpose);
        line("対象", &it.subject);
        for (k, v) in &it.attributes {
            line(&self.field_label(k), &self.attr_value(v).0);
        }
        for (n, p) in it.parts.iter().enumerate() {
            line(&format!("保証 {}", n + 1), &p.title);
            if !p.about.is_empty() {
                line("  説明", &p.about);
            }
            let names: Vec<String> = p.statements.iter().map(|s| name(s)).collect();
            line("  命題", &names.join(", "));
        }
        if it.parts.is_empty() {
            let names: Vec<String> = it.statements.iter().map(|s| name(s)).collect();
            line("索引に挙げられた定理", &names.join(", "));
        }
        for (key, items) in &it.notes {
            t.push_str(&self.note_label(key));
            t.push_str(":\n");
            for x in items {
                t.push_str("  - ");
                t.push_str(x);
                t.push('\n');
            }
        }
        t
    }

    fn listed_text(&self, l: &Listed) -> String {
        self.item_text(&l.item, &|dg| {
            l.item.statements.iter().position(|s| s == dg).and_then(|i| l.names.get(i)).map_or(dg.to_string(), |n| self.split(n).1.to_string())
        })
    }

    fn note_label(&self, key: &str) -> String {
        for (suffix, label) in [(".scope", "適用範囲"), (".limits", "保証対象外"), (".trust", "外部信頼境界")] {
            if key.ends_with(suffix) {
                return label.to_string();
            }
        }
        self.field_label(key)
    }

    /// A statement of a requirement: documentation comment, Lean's notation, the
    /// definitions it names (opened in place), and the details.
    fn prop(&self, b: &mut String, d: &Decl, s: Option<&Statement>, root: &str, anchors: &mut BTreeSet<String>, templates: &mut BTreeSet<String>) {
        let anchor = ident(&d.name);
        if anchors.insert(anchor.clone()) {
            b.push_str(&format!("<section class=\"prop\" id=\"f-{}\">", anchor));
        } else {
            b.push_str("<section class=\"prop\">");
        }
        b.push_str(&format!("<h3><span class=\"kd\">{}</span><span class=\"x\">", if Self::is_statement(d) { "命題" } else { kind_ja(&d.kind) }));
        escape_into(b, self.split(&d.name).1);
        b.push_str("</span>");
        self.decl_mark(b, &d.name);
        b.push_str("</h3>");
        match &d.doc {
            Some(doc) => {
                b.push_str("<div class=\"doc\">");
                b.push_str(&self.markdown(root, doc));
                b.push_str("</div>");
            }
            None => b.push_str("<p class=\"none\">この命題に説明（docstring）は書かれていない</p>"),
        }
        self.concise(b, d, root);
        self.defs_in_place(b, d, templates);
        b.push_str("<details class=\"tech\"><summary>詳細（Lean の原文・入れ子の論理構造・依存・公理・識別子）</summary>");
        self.source(b, d, true, "Lean の原文（正確な形。証明を含む）");
        let nested = if matches!(d.kind.as_str(), "theorem" | "axiom") {
            Some(&d.signature)
        } else if d.pp.as_ref().map_or(false, |p| p.body.is_some()) {
            d.body.as_ref()
        } else {
            None
        };
        if let Some(n) = nested {
            if size(n, 4000) < 4000 {
                b.push_str("<details><summary>入れ子の論理構造（∀・→・∧ などの及ぶ範囲を枠で示す）</summary><div class=\"ltw\">");
                let mut ex = Ex::new(self, root);
                ex.tree(b, n);
                b.push_str("</div></details>");
            }
        }
        match s.map(|s| &s.closure) {
            Some(Some(cl)) => {
                let ext = cl.iter().filter(|n| self.decl(n).map_or(false, |t| t.external)).count();
                let own: Vec<&String> = cl.iter().skip(1).filter(|n| self.decl(n).map_or(false, |t| !t.external && t.parent.is_none())).collect();
                b.push_str(&format!(
                    "<details><summary>推移的に依存する宣言（{} 件。うち、人が書いたこのプロジェクトの宣言 {} 件、外部ライブラリ {} 件）</summary><ul class=\"names\">",
                    cl.len().saturating_sub(1),
                    own.len(),
                    ext
                ));
                let ex = Ex::new(self, root);
                for n in own {
                    b.push_str("<li>");
                    ex.name(b, n);
                    self.decl_mark(b, n);
                    b.push_str("</li>");
                }
                b.push_str("</ul><p class=\"meta\">証明の中だけで使われるものは含まない。</p></details>");
            }
            Some(None) => b.push_str("<div class=\"warnbox\">推移的な依存関係を<strong>確定できない</strong>（依存情報が得られない宣言がある、または探索の上限に達した）。依存なしではない。</div>"),
            None => {}
        }
        self.meta(b, d, root);
        b.push_str("</details></section>");
    }

    fn missing_statement(b: &mut String, digest: &str) {
        b.push_str("<div class=\"warnbox\">索引に挙げられた命題を表示できない（抽出されていない）。内容の識別子: <code>");
        escape_into(b, digest);
        b.push_str("</code></div>");
    }

    /// The text handed to an external AI: what the author wrote, the source of the
    /// statements, and the source of the definitions they name.
    fn bundle(&self, r: &Requirement, shown: &[&Decl]) -> String {
        let name_of = |dg: &str| r.statements.iter().find(|s| s.digest == dg).and_then(|s| s.name.as_deref()).map_or(dg.to_string(), |n| self.split(n).1.to_string());
        let mut t = format!("# 要件 {} {}\n\n## 作者の記載（Lean の索引に書かれた文）\n", r.item.id, r.item.title);
        t.push_str(&self.item_text(&r.item, &name_of));
        t.push_str("\n## 命題（Lean の原文）\n");
        let mut defs: Vec<&Decl> = Vec::new();
        for d in shown {
            t.push_str(&format!("\n-- {}\n", strip_private(&d.name)));
            t.push_str(d.source.as_deref().unwrap_or("（原文を取得できなかった）"));
            t.push('\n');
            for (n, _) in &d.references {
                if let Some(c) = self.decl(n) {
                    if !c.external && c.parent.is_none() && c.kind != "theorem" && !shown.iter().any(|x| x.name == c.name) && !defs.iter().any(|x| x.name == c.name) {
                        // a field or constructor is in the source of its type
                        if matches!(c.kind.as_str(), "constructor") || self.decl(&c.name[..last_dot(&c.name).unwrap_or(0)]).map_or(false, |p| p.kind == "structure") {
                            continue;
                        }
                        defs.push(c);
                    }
                }
            }
        }
        t.push_str("\n## 命題が直接参照する定義（Lean の原文。推移的な依存は含まない）\n");
        for c in defs {
            t.push_str(&format!("\n-- {}\n", strip_private(&c.name)));
            t.push_str(c.source.as_deref().unwrap_or("（原文を取得できなかった）"));
            t.push('\n');
        }
        t
    }

    fn req_page(&self, i: usize, opts: &Options, prev: Option<usize>, next: Option<usize>) -> String {
        let d = self.d;
        let root = "../";
        let r = &d.requirements[i];
        let it = &r.item;
        let key = it.key();
        let mut b = String::new();
        let mut templates = BTreeSet::new();
        let mut anchors = BTreeSet::new();
        let by_digest = |dg: &str| r.statements.iter().find(|s| s.digest == dg);
        let decl_of = |dg: &str| by_digest(dg).filter(|s| s.available).and_then(|s| s.name.as_deref()).and_then(|n| self.decl(n));
        let direct: BTreeSet<&str> = it.parts.iter().flat_map(|p| p.statements.iter().map(|s| s.as_str())).collect();

        b.push_str("<p class=\"bc\"><a href=\"../index.html\">");
        escape_into(&mut b, &self.title);
        b.push_str("</a> › ");
        if it.target.is_empty() {
            b.push_str(&format!("<a href=\"../reqs.html#g-{}\">", ident(&it.group)));
            escape_into(&mut b, &self.group_title(opts, &it.group));
            b.push_str("</a>");
            if !d.targets.is_empty() {
                b.push_str(" › 全般（検証対象なし）");
            }
        } else {
            let known = d.targets.iter().any(|t| t.name == it.target);
            if known {
                b.push_str("<a href=\"../");
                escape_into(&mut b, &Self::target_path(&it.target));
                b.push_str("\">");
            }
            escape_into(&mut b, &it.target);
            b.push(' ');
            escape_into(&mut b, self.target_title(&it.target));
            if known {
                b.push_str("</a>");
            }
        }
        if !it.category.is_empty() {
            b.push_str(" › ");
            escape_into(&mut b, &it.category);
        }
        b.push_str("</p><h1><span class=\"rid\">");
        escape_into(&mut b, &it.id);
        b.push_str("</span>");
        escape_into(&mut b, &it.title);
        b.push_str("</h1>");
        if d.compared {
            match self.status.get(&key) {
                Some(st) => {
                    b.push_str("<p>比較対象との違い:");
                    mark(&mut b, Some(st));
                    b.push_str(" — <a href=\"../diff/");
                    escape_into(&mut b, &key_file(&key));
                    b.push_str(".html\">この要件の差分を見る</a></p>");
                }
                None => b.push_str("<p class=\"meta\">比較対象との違い: この要件にも、命題が依存する定義にも、違いは見つかっていない（意味が同じであることの証明ではない）。</p>"),
            }
        }

        // what the requirement is: the words of its author
        b.push_str("<dl class=\"sum\"><dt>目的</dt><dd>");
        written(&mut b, &it.purpose);
        b.push_str("</dd><dt>対象</dt><dd>");
        written(&mut b, &it.subject);
        b.push_str("</dd>");
        for (k, v) in &it.attributes {
            b.push_str("<dt>");
            escape_into(&mut b, &self.field_label(k));
            b.push_str("</dt><dd>");
            let (name, doc) = self.attr_value(v);
            match doc {
                Some(doc) => {
                    escape_into(&mut b, &first_line(doc));
                    b.push_str(" <span class=\"loc\">Lean での値: <code>");
                    escape_into(&mut b, &name);
                    b.push_str("</code></span>");
                }
                None => escape_into(&mut b, &name),
            }
            b.push_str("</dd>");
        }
        b.push_str("<dt>保証</dt><dd>");
        if it.parts.is_empty() {
            b.push_str("<span class=\"none\">保証の単位は書かれていない</span>（索引が、要件を直接述べる命題と補助定理を区別していない。<a href=\"#listed\">索引に挙げられた定理</a>を参照）");
        } else {
            b.push_str("<ol class=\"gl\">");
            for (k, part) in it.parts.iter().enumerate() {
                b.push_str(&format!("<li><a href=\"#g{}\">", k + 1));
                escape_into(&mut b, &part.title);
                b.push_str("</a>");
                for dg in &part.statements {
                    if let Some(c) = decl_of(dg) {
                        b.push_str(&format!(" <span class=\"pl\">— 命題 <a class=\"x\" href=\"#f-{}\">", ident(&c.name)));
                        escape_into(&mut b, self.split(&c.name).1);
                        b.push_str("</a></span>");
                    }
                }
                b.push_str("</li>");
            }
            b.push_str("</ol>");
        }
        b.push_str("</dd>");
        let mut shown_notes: BTreeSet<&str> = BTreeSet::new();
        for (suffix, label) in [(".scope", "適用範囲"), (".limits", "保証対象外"), (".trust", "外部信頼境界")] {
            b.push_str(&format!("<dt>{}</dt><dd>", label));
            match it.notes.iter().find(|n| n.0.ends_with(suffix)) {
                Some((k, items)) => {
                    shown_notes.insert(k.as_str());
                    b.push_str("<ul>");
                    for x in items {
                        b.push_str("<li>");
                        escape_into(&mut b, x);
                        b.push_str("</li>");
                    }
                    b.push_str("</ul>");
                }
                None => b.push_str("<span class=\"none\">記載なし</span>"),
            }
            b.push_str("</dd>");
        }
        for (k, items) in &it.notes {
            if shown_notes.contains(k.as_str()) {
                continue;
            }
            b.push_str("<dt>");
            escape_into(&mut b, &self.field_label(k));
            b.push_str("</dt><dd><ul>");
            for x in items {
                b.push_str("<li>");
                escape_into(&mut b, x);
                b.push_str("</li>");
            }
            b.push_str("</ul></dd>");
        }
        b.push_str("<dt>関連する目的</dt><dd>");
        let goals = self.goals_of(&key);
        if d.goals.is_empty() {
            b.push_str("<span class=\"none\">目的のツリーは定義されていない</span>");
        } else if goals.is_empty() {
            b.push_str("<span class=\"none\">どの目的にも挙げられていない</span>");
        } else {
            for (k, g) in goals.iter().enumerate() {
                if k > 0 {
                    b.push_str("<br>");
                }
                b.push_str(&format!("<a href=\"../goals.html#g-{}\">", ident(&g.id)));
                escape_into(&mut b, &g.id);
                b.push_str("</a> ");
                escape_into(&mut b, &g.title);
            }
        }
        b.push_str("</dd><dt>未記載・課題</dt><dd>");
        let mut gaps: Vec<String> = Vec::new();
        if it.parts.is_empty() {
            gaps.push("要件を直接述べる命題と、保証の単位が、索引に書かれていない。".into());
        }
        for (k, p) in it.parts.iter().enumerate() {
            if p.statements.is_empty() {
                gaps.push(format!("保証 {} を直接述べる命題が挙げられていない。", k + 1));
            }
        }
        let lost = r.statements.iter().filter(|s| !s.available || s.name.is_none()).count();
        if lost > 0 {
            gaps.push(format!("索引に挙げられた命題のうち {} 件を表示できない（抽出されていない）。", lost));
        }
        let open = r.statements.iter().filter(|s| s.closure.is_none()).count();
        if open > 0 {
            gaps.push(format!("命題 {} 件の依存関係を確定できない（依存なしではない）。", open));
        }
        gaps.push("具体例（正例・反例・前提外）は記載されていない。".into());
        b.push_str("<ul>");
        for g in gaps {
            b.push_str("<li>");
            escape_into(&mut b, &g);
            b.push_str("</li>");
        }
        b.push_str("</ul></dd><dt>検証の結果</dt><dd>証明の結果・実データの検査結果は、このカタログでは<strong>実施していない</strong>。<span class=\"loc\">定理は、コンパイル済みの Lean 環境に証明つきで登録されているものを表示している（カタログは証明を再検査しない）。定義として書かれた命題は、成り立つことが示されたものではない。</span></dd></dl>");
        b.push_str("<p class=\"meta\">上の欄は、作者が Lean に書いた文をそのまま表示している。Lean 命題と意味が一致することは、機械的には保証されていない。下の命題の表示は、Lean が命題を解釈した結果を Lean 自身の表記で印字したもの。</p>");

        // the guarantees, each with the statements that state it
        let mut shown: Vec<&Decl> = Vec::new();
        for (k, part) in it.parts.iter().enumerate() {
            b.push_str(&format!("<h2 id=\"g{}\"><span class=\"gno\">保証 {}</span>", k + 1, k + 1));
            escape_into(&mut b, &part.title);
            b.push_str("</h2>");
            if !part.about.is_empty() {
                b.push_str("<p>");
                escape_into(&mut b, &part.about);
                b.push_str("<span class=\"by\">作者の記載</span></p>");
            }
            if part.statements.is_empty() {
                b.push_str("<div class=\"warnbox\">この保証を直接述べる命題は、索引に挙げられていない。</div>");
            }
            for dg in &part.statements {
                match decl_of(dg) {
                    Some(c) => {
                        self.prop(&mut b, c, by_digest(dg), root, &mut anchors, &mut templates);
                        shown.push(c);
                    }
                    None => Self::missing_statement(&mut b, dg),
                }
            }
        }
        if it.parts.is_empty() {
            b.push_str(&format!("<h2 id=\"listed\">索引に挙げられた定理 <span class=\"count\">{} 件。直接の命題と補助定理の区別なし</span></h2>", r.statements.len()));
            if r.statements.is_empty() {
                b.push_str("<p class=\"none\">この要件に結びつけられた定理は無い。</p>");
            }
            for s in &r.statements {
                match decl_of(&s.digest) {
                    Some(c) => {
                        self.prop(&mut b, c, Some(s), root, &mut anchors, &mut templates);
                        shown.push(c);
                    }
                    None => Self::missing_statement(&mut b, &s.digest),
                }
            }
        } else {
            let sup: Vec<&Statement> = r.statements.iter().filter(|s| !direct.contains(s.digest.as_str())).collect();
            b.push_str(&format!("<h2 id=\"support\">補助定理・関連定理 <span class=\"count\">{} 件</span></h2>", sup.len()));
            if sup.is_empty() {
                b.push_str("<p class=\"none\">索引がこの要件に挙げている定理は、上の命題だけである。</p>");
            } else {
                b.push_str("<p class=\"lead\">索引がこの要件に挙げている定理のうち、どの保証の直接の命題でもないもの。内容は、リンク先のモジュールのページにある。</p><table><tbody>");
                let ex = Ex::new(self, root);
                for s in sup {
                    match decl_of(&s.digest) {
                        Some(c) => {
                            b.push_str("<tr><td class=\"x\">");
                            ex.name(&mut b, &c.name);
                            self.decl_mark(&mut b, &c.name);
                            b.push_str("</td><td>");
                            escape_into(&mut b, &c.doc.as_deref().map(first_line).unwrap_or_default());
                            b.push_str("</td></tr>");
                        }
                        None => {
                            b.push_str("<tr><td colspan=\"2\" class=\"warn\">表示できない（抽出されていない）: <code>");
                            escape_into(&mut b, &s.digest);
                            b.push_str("</code></td></tr>");
                        }
                    }
                }
                b.push_str("</tbody></table>");
            }
        }

        b.push_str("<h2 id=\"bundle\">外部 AI に渡すためのテキスト</h2><details class=\"tech\"><summary>この要件の記載・命題の原文・直接参照する定義の原文を、1 つのテキストにまとめたもの</summary><p class=\"meta\">Lean の原文と作者の記載を並べただけで、解釈や要約は含まない。Flowtract は AI を呼び出さない。</p><button type=\"button\" class=\"cp\">コピー</button><textarea class=\"bundle\" readonly>");
        escape_into(&mut b, &self.bundle(r, &shown));
        b.push_str("</textarea></details>");

        b.push_str("<nav class=\"pn\">");
        for (x, lab, class) in [(prev, "← 前", "prev"), (next, "次 →", "next")] {
            match x {
                Some(j) => {
                    b.push_str(&format!("<a class=\"{}\" href=\"../", class));
                    escape_into(&mut b, &self.paths[j]);
                    b.push_str("\">");
                    b.push_str(lab);
                    b.push_str("： ");
                    escape_into(&mut b, &d.requirements[j].item.id);
                    b.push(' ');
                    escape_into(&mut b, &d.requirements[j].item.title);
                    b.push_str("</a>");
                }
                None => b.push_str(&format!("<span class=\"{}\"></span>", class)),
            }
        }
        b.push_str("</nav>");
        self.templates(&mut b, root, &templates);
        self.page_at(&format!("{} {}", it.id, it.title), root, &self.paths[i], "", &b)
    }

    // ---- comparison with the second set of requirement artifacts ----

    /// A source text without its leading documentation comment.
    fn strip_doc(src: &str) -> &str {
        let t = src.trim_start();
        if t.starts_with("/--") {
            if let Some(i) = t.find("-/") {
                return t[i + 2..].trim_start();
            }
        }
        t
    }

    /// What differs in a declaration, as sentences. Structural: what part of the term
    /// differs; for a declaration with the same content identity, what part of the text.
    fn decl_change_lines(&self, name: &str) -> Vec<String> {
        let d = self.d;
        let mut out = Vec::new();
        let new = self.decl(name);
        let old = self.old_decls.get(name);
        if let Some((_, kinds)) = d.decl_kinds.iter().find(|x| x.0 == name) {
            let stated = new.map_or(false, |c| Self::is_statement(c));
            for k in kinds {
                out.push(
                    match k.as_str() {
                        "kind" => "宣言の種別が違う",
                        "body" => "定義の内容が違う",
                        "signature" => "型（命題の文）が違う",
                        "variables" => "量化変数・引数（個数・名前の付け方・型）が違う",
                        "premises" => "前提が違う",
                        "conclusion" if stated => "結論の項が違う（前にある変数・前提の数が変わると、結論が指す変数の位置も変わるので、文面が同じでも違いとして検出される。下の印字の比較を参照）",
                        "conclusion" if new.map_or(false, |c| matches!(c.kind.as_str(), "definition" | "opaque")) => "定義の内容（本体）が違う",
                        "conclusion" => "型（構成するもの）が違う",
                        "arrangement" => "変数と前提の並びが違う",
                        "members" => "構成要素（コンストラクタ・フィールド）が違う",
                        _ => "構造を比較できない違いがある",
                    }
                    .to_string(),
                );
            }
            if kinds.is_empty() {
                out.push("内容の識別子が違う（構造のどの部分かは特定できない。原文の差分を参照）".to_string());
            }
        } else if self.decl_mark.get(name) == Some(&"changed") {
            out.push("内容の識別子が違う（構造を比較できない。原文の差分を参照）".to_string());
        }
        if let Some(t) = d.text_changes.iter().find(|t| t.name == name) {
            let (a, b) = (old.and_then(|o| o.source.as_deref()).unwrap_or(""), new.and_then(|c| c.source.as_deref()).unwrap_or(""));
            let (sa, sb) = (Self::strip_doc(a), Self::strip_doc(b));
            let head = |s: &str| s.split(":=").next().unwrap_or("").split_whitespace().collect::<Vec<_>>().join(" ");
            let what = if t.source && sa == sb {
                "説明（docstring）だけが違う"
            } else if t.space_only {
                "空白・改行だけが違う（整形のみ）"
            } else if t.source && new.map_or(false, |c| c.kind == "theorem") && head(sa) == head(sb) {
                "証明コードだけが違う（原文の「:=」より前の、定理の文は同じ）"
            } else if t.source {
                "原文の書き方が違う"
            } else {
                "説明（docstring）だけが違う"
            };
            out.push(format!("{}。内容の識別子（名前・種別・型・内容）は同じ", what));
            if t.doc && t.source && sa != sb {
                out.push("説明（docstring）も違う".to_string());
            }
        }
        out
    }

    /// The comparison of a declaration with the one of the same name in the compared
    /// set: what differs, the two source texts, the requirements that depend on it.
    fn decl_diff(&self, b: &mut String, name: &str, root: &str, with_id: bool) {
        let new = self.decl(name).filter(|c| !c.external);
        let old = self.old_decls.get(name).copied();
        let kind = new.map(|c| c.kind.as_str()).or(old.map(|o| o.kind.as_str())).unwrap_or("");
        if with_id {
            b.push_str(&format!("<section class=\"decl\" id=\"d-{}\"><header>", ident(name)));
        } else {
            b.push_str("<section class=\"decl\"><header>");
        }
        b.push_str(&format!("<span class=\"chip k\">{}</span><h3 class=\"x\">", kind_ja(kind)));
        escape_into(b, strip_private(name));
        b.push_str("</h3>");
        match (old.is_some(), new.is_some()) {
            (true, false) => mark(b, Some("removed")),
            (false, true) => mark(b, Some("added")),
            _ => {}
        }
        if let Some(h) = new.and_then(|c| self.href(root, &c.name)) {
            b.push_str("<a class=\"loc\" href=\"");
            escape_into(b, &h);
            b.push_str("\">現在の宣言</a>");
        }
        b.push_str("</header>");
        let lines = self.decl_change_lines(name);
        if !lines.is_empty() {
            b.push_str("<ul class=\"kinds\">");
            for l in lines {
                b.push_str("<li>");
                escape_into(b, &l);
                b.push_str("</li>");
            }
            b.push_str("</ul>");
        }
        if let (Some(o), Some(n)) = (old.and_then(|o| o.pp.as_ref()), new.and_then(|c| c.pp.as_ref())) {
            let pick = |p: &'a crate::model::Printed| if matches!(kind, "theorem" | "axiom") { p.statement.as_ref() } else { p.body.as_ref() };
            if let (Some(x), Some(y)) = (pick(o), pick(n)) {
                if self.decl_mark.get(name) == Some(&"changed") {
                    reading_compare(b, x, y);
                }
            }
        }
        match (old.and_then(|o| o.source.as_deref()), new.and_then(|c| c.source.as_deref())) {
            (Some(a), Some(n)) => text_diff(b, a, n, "比較対象の原文", "現在の原文"),
            (Some(a), None) if new.is_none() => text_diff(b, a, "", "比較対象の原文", "現在は無い"),
            (None, Some(n)) if old.is_none() => text_diff(b, "", n, "比較対象には無い", "現在の原文"),
            _ => b.push_str("<p class=\"warn\">原文を比較できない（どちらかの側の原文を取得できなかった）。</p>"),
        }
        if let Some(users) = self.users.get(name) {
            b.push_str(&format!("<details><summary>現在の要件のうち、命題がこの宣言に依存するもの（{} 件）</summary>", users.len()));
            self.req_refs(b, root, users);
            b.push_str("</details>");
        }
        b.push_str("</section>");
    }

    fn goal_text(g: &Goal) -> String {
        let reqs: Vec<String> = g.requirements.iter().map(|(t, i)| if t.is_empty() { i.clone() } else { format!("{} {}", t, i) }).collect();
        format!(
            "ID: {}\n題名: {}\n説明: {}\n親: {}\n要件: {}\n検証対象: {}\n",
            g.id,
            g.title,
            if g.about.is_empty() { "（記載なし）" } else { &g.about },
            if g.parent.is_empty() { "（なし）" } else { &g.parent },
            reqs.join(", "),
            g.targets.join(", ")
        )
    }

    fn diff_note(b: &mut String) {
        b.push_str("<p class=\"note\">ここに示すのは、文面と構造の違いである。構造が違うことは、意味が変わったことの証明ではない。違いが見つからないことも、意味が同じであることの証明ではない。同値・非同値は、ここでは判定しない（差分検証・同値検証とは別のもの）。依存する定義の違いは「影響の可能性」であり、影響があることの証明ではない。</p>");
    }

    /// The overview of the comparison: requirements by verification target, purposes,
    /// declarations.
    fn diff_page(&self, opts: &Options) -> String {
        let d = self.d;
        let mut b = String::from("<h1>差分</h1>");
        let (Some(df), true) = (&d.diff, d.compared) else {
            b.push_str("<p class=\"note\">比較対象が指定されていないので、差分は<strong>作成していない</strong>。比較するには、比較対象とする要件一式（ベースライン）を指定してカタログを生成する。Flowtract は過去の版を保存しない。</p>");
            return self.page_at("差分", "", "", "diff", &b);
        };
        b.push_str("<p class=\"lead\">指定された比較対象（古い側）と、このカタログ（新しい側）の違い。</p>");
        Self::diff_note(&mut b);
        b.push_str(DIFF_BAR);
        let c = self.change_counts(&|_| true);
        b.push_str("<h2 id=\"reqs\">要件</h2><p>");
        b.push_str(if c.is_empty() { "要件に違いはない。" } else { &c });
        b.push_str("</p>");
        // by index and verification target, in the order of the side bar
        let mut places: Vec<(String, String)> = Vec::new();
        for k in d.requirements.iter().map(|r| r.item.key()).chain(df.removed.iter().map(|l| l.item.key())) {
            let p = (k.0, k.1);
            if !places.contains(&p) {
                places.push(p);
            }
        }
        let many_groups = places.iter().map(|p| &p.0).collect::<BTreeSet<_>>().len() > 1;
        for (g, t) in &places {
            let rows: Vec<usize> = (0..d.requirements.len())
                .filter(|i| {
                    let it = &d.requirements[*i].item;
                    &it.group == g && &it.target == t && self.status.contains_key(&it.key())
                })
                .collect();
            let gone: Vec<&Listed> = df.removed.iter().filter(|l| &l.item.group == g && &l.item.target == t).collect();
            if rows.is_empty() && gone.is_empty() {
                continue;
            }
            b.push_str("<h3>");
            if many_groups {
                escape_into(&mut b, &self.group_title(opts, g));
                b.push_str(" › ");
            }
            if t.is_empty() {
                b.push_str(if d.targets.is_empty() { "要件" } else { "全般（検証対象なし）" });
            } else {
                escape_into(&mut b, t);
                b.push(' ');
                escape_into(&mut b, self.target_title(t));
            }
            b.push_str("</h3><table><thead><tr><th>状態</th><th>要件</th><th>何が違うか</th></tr></thead><tbody>");
            for i in rows {
                let it = &d.requirements[i].item;
                let key = it.key();
                let st = self.status[&key];
                b.push_str("<tr><td class=\"n\">");
                mark(&mut b, Some(st));
                b.push_str("</td><td><a href=\"diff/");
                escape_into(&mut b, &key_file(&key));
                b.push_str(".html\">");
                escape_into(&mut b, &it.id);
                b.push_str("</a> ");
                escape_into(&mut b, &it.title);
                b.push_str("</td><td>");
                match st {
                    "changed" => {
                        if let Some(x) = df.changed.iter().find(|x| x.new.item.key() == key) {
                            let ks: Vec<&str> = x.kinds.iter().map(|k| item_change_ja(k)).collect();
                            escape_into(&mut b, &ks.join("、"));
                        }
                    }
                    "affected" => {
                        if let Some(x) = df.affected.iter().find(|x| x.key == key) {
                            b.push_str("要件自体は同じ。依存する定義に違いがある: ");
                            let mut names: Vec<&str> = Vec::new();
                            for c in &x.causes {
                                let n = self.split(&c.name).1;
                                if self.decl(&c.name).map_or(true, |t| t.parent.is_none()) && !names.contains(&n) {
                                    names.push(n);
                                }
                            }
                            let more = names.len().saturating_sub(8);
                            names.truncate(8);
                            b.push_str("<span class=\"x\">");
                            escape_into(&mut b, &names.join(", "));
                            b.push_str("</span>");
                            if more > 0 {
                                b.push_str(&format!(" ほか {} 件", more));
                            }
                        }
                    }
                    "unconfirmed" => b.push_str("依存関係を比較できない（変更なしではない）"),
                    "added" => b.push_str("比較対象には無い"),
                    _ => {}
                }
                b.push_str("</td></tr>");
            }
            for l in gone {
                b.push_str("<tr><td class=\"n\">");
                mark(&mut b, Some("removed"));
                b.push_str("</td><td><a href=\"diff/removed--");
                escape_into(&mut b, &key_file(&l.item.key()));
                b.push_str(".html\">");
                escape_into(&mut b, &l.item.id);
                b.push_str("</a> ");
                escape_into(&mut b, &l.item.title);
                b.push_str("</td><td>現在の側には無い（削除が正しいかどうかは、このカタログでは判断しない）</td></tr>");
            }
            b.push_str("</tbody></table>");
        }

        b.push_str("<h2 id=\"goals\">目的と、目的との関連</h2>");
        if df.goals_added.is_empty() && df.goals_removed.is_empty() && df.links.is_empty() && df.targets_added.is_empty() && df.targets_removed.is_empty() {
            b.push_str("<p class=\"none\">目的、検証対象の説明、目的と要件の関連に違いはない。</p>");
        }
        let mut ids: Vec<&str> = Vec::new();
        for g in df.goals_removed.iter().chain(df.goals_added.iter()) {
            if !ids.contains(&g.id.as_str()) {
                ids.push(&g.id);
            }
        }
        for id in ids {
            let old = df.goals_removed.iter().find(|g| g.id == id);
            let new = df.goals_added.iter().find(|g| g.id == id);
            b.push_str("<h3>目的 ");
            escape_into(&mut b, id);
            b.push(' ');
            escape_into(&mut b, new.or(old).map_or("", |g| g.title.as_str()));
            mark(&mut b, Some(match (old.is_some(), new.is_some()) {
                (true, true) => "changed",
                (false, _) => "added",
                _ => "removed",
            }));
            b.push_str("</h3>");
            text_diff(&mut b, &old.map(Self::goal_text).unwrap_or_default(), &new.map(Self::goal_text).unwrap_or_default(), "比較対象", "現在");
        }
        if !df.links.is_empty() {
            b.push_str("<h3>要件が挙げられている目的の変化</h3><table><thead><tr><th>要件</th><th>比較対象での目的</th><th>現在の目的</th></tr></thead><tbody>");
            let none = "<span class=\"none\">なし</span>";
            for l in &df.links {
                b.push_str("<tr><td>");
                if !l.key.1.is_empty() {
                    b.push_str("<span class=\"loc\">");
                    escape_into(&mut b, &l.key.1);
                    b.push_str("</span> ");
                }
                match self.by_key.get(&l.key) {
                    Some(i) => self.req_link(&mut b, "", *i),
                    None => {
                        escape_into(&mut b, &l.key.2);
                        mark(&mut b, Some("removed"));
                    }
                }
                b.push_str("</td><td>");
                if l.old.is_empty() {
                    b.push_str(none);
                }
                escape_into(&mut b, &l.old.join("、"));
                b.push_str("</td><td>");
                if l.new.is_empty() {
                    b.push_str(none);
                }
                escape_into(&mut b, &l.new.join("、"));
                b.push_str("</td></tr>");
            }
            b.push_str("</tbody></table>");
        }
        let mut names: Vec<&str> = Vec::new();
        for t in df.targets_removed.iter().chain(df.targets_added.iter()) {
            if !names.contains(&t.name.as_str()) {
                names.push(&t.name);
            }
        }
        for n in names {
            let text = |t: &crate::model::Target| format!("名前: {}\n題名: {}\n説明: {}\n", t.name, t.title, t.about);
            let old = df.targets_removed.iter().find(|t| t.name == n);
            let new = df.targets_added.iter().find(|t| t.name == n);
            b.push_str("<h3>検証対象の説明 ");
            escape_into(&mut b, n);
            b.push_str("</h3>");
            text_diff(&mut b, &old.map(text).unwrap_or_default(), &new.map(text).unwrap_or_default(), "比較対象", "現在");
        }

        b.push_str("<h2 id=\"decls\">宣言</h2>");
        let own = |n: &str| self.decl(n).map_or(false, |c| !c.external && c.parent.is_none());
        let mut rows: Vec<(&str, &str)> = Vec::new();
        if let Some(c) = &d.decl_changes {
            rows.extend(c.changed.iter().filter(|n| own(n)).map(|n| (n.as_str(), "内容が違う")));
            rows.extend(d.text_changes.iter().filter(|t| own(&t.name)).map(|t| (t.name.as_str(), "文言だけが違う")));
            rows.extend(c.added.iter().filter(|n| own(n)).map(|n| (n.as_str(), "追加")));
            rows.extend(c.removed.iter().filter(|n| self.old_decls.get(n.as_str()).map_or(false, |o| o.source.is_some())).map(|n| (n.as_str(), "削除")));
        }
        if rows.is_empty() {
            b.push_str("<p class=\"none\">人が書いた宣言に違いはない。</p>");
        } else {
            b.push_str("<p class=\"lead\">人が書いた宣言（定義・定理・型）のうち、比較対象と違うもの。原文の差分は<a href=\"diff/decls.html\">宣言の差分</a>にある。</p><table><thead><tr><th>宣言</th><th>状態</th><th>何が違うか</th><th>依存する要件</th></tr></thead><tbody>");
            for (n, st) in rows {
                b.push_str(&format!("<tr><td class=\"x\"><a href=\"diff/decls.html#d-{}\">", ident(n)));
                escape_into(&mut b, strip_private(n));
                b.push_str(&format!("</a></td><td class=\"n\">{}</td><td>", st));
                escape_into(&mut b, &self.decl_change_lines(n).join("。"));
                b.push_str(&format!("</td><td class=\"n\">{} 件</td></tr>", self.users.get(n).map_or(0, |u| u.len())));
            }
            b.push_str("</tbody></table>");
        }
        self.page_at("差分", "", "", "diff", &b)
    }

    /// The comparison of every declaration that differs.
    fn diff_decls_page(&self) -> String {
        let d = self.d;
        let root = "../";
        let mut b = String::from("<p class=\"bc\"><a href=\"../diff.html\">差分</a> › 宣言</p><h1>宣言の差分</h1><p class=\"lead\">人が書いた宣言のうち、比較対象と違うもの。左が比較対象（古い側）、右が現在（新しい側）の Lean の原文。</p>");
        Self::diff_note(&mut b);
        b.push_str(DIFF_BAR);
        let own = |n: &str| self.decl(n).map_or(false, |c| !c.external && c.parent.is_none());
        let Some(c) = &d.decl_changes else { return self.page_at("宣言の差分", root, "", "diff", &b) };
        let was_own = |n: &str| self.old_decls.get(n).map_or(false, |o| o.source.is_some());
        let sections: [(&str, Vec<&str>); 4] = [
            ("内容が違う宣言", c.changed.iter().map(|n| n.as_str()).filter(|n| own(n)).collect()),
            ("文言だけが違う宣言（内容の識別子は同じ）", d.text_changes.iter().map(|t| t.name.as_str()).filter(|n| own(n)).collect()),
            ("比較対象には無い宣言（追加）", c.added.iter().map(|n| n.as_str()).filter(|n| own(n)).collect()),
            ("現在は無い宣言（削除）", c.removed.iter().map(|n| n.as_str()).filter(|n| was_own(n)).collect()),
        ];
        for (title, names) in &sections {
            b.push_str(&format!("<h2>{} <span class=\"count\">{} 件</span></h2>", title, names.len()));
            if names.is_empty() {
                b.push_str("<p class=\"none\">無い。</p>");
            }
            for n in names {
                self.decl_diff(&mut b, n, root, true);
            }
        }
        let ext_added: Vec<&str> = c.added.iter().map(|n| n.as_str()).filter(|n| !own(n)).collect();
        let ext_removed: Vec<&str> = c.removed.iter().map(|n| n.as_str()).filter(|n| !was_own(n)).collect();
        let ext_changed: Vec<&str> = c.changed.iter().map(|n| n.as_str()).filter(|n| !own(n)).collect();
        b.push_str("<h2>外部ライブラリの宣言・Lean が生成した宣言</h2><p class=\"lead\">名前だけを示す（原文は無い）。参照されるようになったもの、参照されなくなったもの、内容の識別子が違うもの。</p>");
        for (label, list) in [("新しく現れたもの", ext_added), ("現れなくなったもの", ext_removed), ("内容の識別子が違うもの", ext_changed)] {
            b.push_str(&format!("<details><summary>{}（{} 件）</summary><ul class=\"names\">", label, list.len()));
            for n in list {
                b.push_str("<li class=\"x\">");
                escape_into(&mut b, strip_private(n));
                b.push_str("</li>");
            }
            b.push_str("</ul></details>");
        }
        self.page_at("宣言の差分", root, "", "diff", &b)
    }

    fn path_line(&self, b: &mut String, root: &str, path: &[String]) {
        if path.is_empty() {
            b.push_str("<p class=\"path warn\">参照の経路は表示できない（確認できた経路が無い）。依存していないという意味ではない。</p>");
            return;
        }
        b.push_str("<p class=\"path\">参照の経路: ");
        let ex = Ex::new(self, root);
        for (k, n) in path.iter().enumerate() {
            if k > 0 {
                b.push_str("<span class=\"ar\">→</span>");
            }
            ex.name(b, n);
        }
        b.push_str("<span class=\"loc\">（左の宣言が、右の宣言を参照している）</span></p>");
    }

    fn link_change(&self, b: &mut String, key: &Key) {
        let Some(df) = &self.d.diff else { return };
        b.push_str("<h2>目的との関連</h2>");
        match df.links.iter().find(|l| &l.key == key) {
            Some(l) => {
                let show = |v: &[String]| if v.is_empty() { "なし".to_string() } else { v.join("、") };
                b.push_str("<p>この要件を挙げている目的が違う。比較対象: ");
                escape_into(b, &show(&l.old));
                b.push_str(" ／ 現在: ");
                escape_into(b, &show(&l.new));
                b.push_str("（<a href=\"../diff.html#goals\">目的の差分</a>）</p>");
            }
            None => b.push_str("<p class=\"none\">この要件を挙げている目的に違いはない。</p>"),
        }
    }

    /// The source of a statement that only one of the two sets lists.
    fn one_sided(&self, b: &mut String, root: &str, name: &str, old_side: bool) {
        b.push_str("<h3 class=\"x\">");
        escape_into(b, strip_private(name));
        b.push_str("</h3>");
        let src = if old_side {
            self.old_decls.get(name).and_then(|o| o.source.as_deref()).or_else(|| self.decl(name).and_then(|c| c.source.as_deref()))
        } else {
            self.decl(name).and_then(|c| c.source.as_deref())
        };
        match src {
            Some(s) if old_side => text_diff(b, s, "", "比較対象の原文", "現在の要件には無い"),
            Some(s) => text_diff(b, "", s, "比較対象の要件には無い", "現在の原文"),
            None => b.push_str("<p class=\"warn\">原文を取得できなかった。</p>"),
        }
        if !old_side {
            if let Some(h) = self.href(root, name) {
                b.push_str("<p class=\"meta\"><a href=\"");
                escape_into(b, &h);
                b.push_str("\">現在の宣言</a></p>");
            }
        }
    }

    fn diff_head(&self, b: &mut String, it: &Item, st: &str, current: Option<usize>) {
        b.push_str("<p class=\"bc\"><a href=\"../index.html\">");
        escape_into(b, &self.title);
        b.push_str("</a> › <a href=\"../diff.html\">差分</a>");
        if !it.target.is_empty() {
            b.push_str(" › ");
            escape_into(b, &it.target);
            b.push(' ');
            escape_into(b, self.target_title(&it.target));
        }
        b.push_str("</p><h1><span class=\"rid\">");
        escape_into(b, &it.id);
        b.push_str("</span>");
        escape_into(b, &it.title);
        mark(b, Some(st));
        b.push_str("</h1>");
        match current {
            Some(i) => {
                b.push_str("<p>差分の表示。<a href=\"../");
                escape_into(b, &self.paths[i]);
                b.push_str("\">通常の表示（現在の要件のページ）に切り替える</a></p>");
            }
            None => b.push_str("<p>比較対象にだけある要件。現在の側にページは無い。削除が正しいかどうかは、このカタログでは判断しない。</p>"),
        }
    }

    /// The pages of the comparison: one for every requirement that differs.
    fn diff_req_pages(&self, out: &mut Vec<(String, String)>) {
        let d = self.d;
        let Some(df) = &d.diff else { return };
        let root = "../";
        for (i, r) in d.requirements.iter().enumerate() {
            let key = r.item.key();
            // the page of a key belongs to the first requirement with it
            if self.by_key.get(&key) != Some(&i) {
                continue;
            }
            let Some(st) = self.status.get(&key).copied() else { continue };
            let mut b = String::new();
            self.diff_head(&mut b, &r.item, st, Some(i));
            Self::diff_note(&mut b);
            b.push_str(DIFF_BAR);
            match st {
                "changed" => {
                    let Some(x) = df.changed.iter().find(|x| x.new.item.key() == key) else { continue };
                    b.push_str("<h2>何が違うか</h2><ul class=\"kinds\">");
                    for k in &x.kinds {
                        b.push_str(&format!("<li>{}</li>", item_change_ja(k)));
                    }
                    b.push_str("</ul><h2>作者の記載</h2><p class=\"lead\">題名・目的・保証・注記など、索引に書かれた文。</p>");
                    text_diff(&mut b, &self.listed_text(&x.old), &self.listed_text(&x.new), "比較対象", "現在");
                    b.push_str("<h2>命題</h2>");
                    let mut same: Vec<&str> = Vec::new();
                    for n in &x.new.names {
                        if !x.old.names.contains(n) {
                            b.push_str("<p>この要件に加わった命題:</p>");
                            self.one_sided(&mut b, root, n, false);
                        } else if self.decl_mark.contains_key(n.as_str()) {
                            self.decl_diff(&mut b, n, root, false);
                        } else {
                            same.push(n);
                        }
                    }
                    for n in &x.old.names {
                        if !x.new.names.contains(n) {
                            b.push_str("<p>この要件から外れた命題:</p>");
                            self.one_sided(&mut b, root, n, true);
                        }
                    }
                    if !same.is_empty() {
                        b.push_str("<p class=\"meta\">違いのない命題: <span class=\"x\">");
                        let short: Vec<&str> = same.iter().map(|n| self.split(n).1).collect();
                        escape_into(&mut b, &short.join(", "));
                        b.push_str("</span></p>");
                    }
                    // definitions the statements reach that differ
                    let mut causes: BTreeSet<&str> = BTreeSet::new();
                    for s in &r.statements {
                        if let Some(cl) = &s.closure {
                            for n in cl.iter().skip(1) {
                                if self.decl(n).map_or(false, |c| !c.external && c.parent.is_none()) && matches!(self.decl_mark.get(n.as_str()), Some(&"changed") | Some(&"added")) {
                                    causes.insert(n.as_str());
                                }
                            }
                        }
                    }
                    b.push_str("<h2>命題が依存する定義の違い</h2>");
                    if causes.is_empty() {
                        b.push_str("<p class=\"none\">現在の命題が依存する定義のうち、内容が違うものは見つかっていない。</p>");
                    } else {
                        b.push_str("<p class=\"lead\">現在の命題が（直接または推移的に）依存する定義のうち、内容が違う、または新しいもの。</p><ul class=\"plain\">");
                        for n in causes {
                            b.push_str(&format!("<li><a class=\"x\" href=\"decls.html#d-{}\">", ident(n)));
                            escape_into(&mut b, strip_private(n));
                            b.push_str("</a>");
                            self.decl_mark(&mut b, n);
                            b.push_str("</li>");
                        }
                        b.push_str("</ul>");
                    }
                    self.link_change(&mut b, &key);
                }
                "added" => {
                    let Some(x) = df.added.iter().find(|x| x.item.key() == key) else { continue };
                    b.push_str("<h2>作者の記載</h2>");
                    text_diff(&mut b, "", &self.listed_text(x), "比較対象には無い", "現在");
                    b.push_str("<h2>命題</h2>");
                    for n in &x.names {
                        self.one_sided(&mut b, root, n, false);
                    }
                    self.link_change(&mut b, &key);
                }
                "affected" => {
                    let Some(x) = df.affected.iter().find(|x| x.key == key) else { continue };
                    b.push_str("<h2>影響の可能性</h2><p>この要件の記載と命題は、比較対象と同じである。命題が依存する定義に、内容の違うものがある。定義の違いが、この要件の意味を変えるかどうかは、<strong>ここでは判定していない</strong>。</p>");
                    // a declaration a person wrote has its comparison on the page of declarations
                    let written_decl = |n: &str| match self.decl(n) {
                        Some(c) => !c.external && c.parent.is_none(),
                        None => self.old_decls.get(n).map_or(false, |o| o.source.is_some()),
                    };
                    let mut seen: Vec<(&str, &str)> = Vec::new();
                    let mut generated: BTreeSet<&str> = BTreeSet::new();
                    for c in &x.causes {
                        if !written_decl(&c.name) {
                            generated.insert(c.name.as_str());
                            continue;
                        }
                        if seen.contains(&(c.name.as_str(), c.change.as_str())) {
                            continue;
                        }
                        seen.push((&c.name, &c.change));
                        b.push_str("<h3 class=\"x\">");
                        escape_into(&mut b, strip_private(&c.name));
                        b.push_str(match c.change.as_str() {
                            "added" => "<span class=\"mk added\">比較対象には無い</span>",
                            "removed" => "<span class=\"mk removed\">現在は無い</span>",
                            _ => "<span class=\"mk changed\">内容が違う</span>",
                        });
                        b.push_str("</h3>");
                        let lines = self.decl_change_lines(&c.name);
                        if !lines.is_empty() {
                            b.push_str("<p>");
                            escape_into(&mut b, &lines.join("。"));
                            b.push_str("</p>");
                        }
                        self.path_line(&mut b, root, &c.path);
                        b.push_str(&format!("<p><a href=\"decls.html#d-{}\">この定義の差分（原文）</a></p>", ident(&c.name)));
                    }
                    if !generated.is_empty() {
                        b.push_str(&format!("<details><summary>Lean が生成した宣言のうち、内容の識別子が違う・新しい・無くなったもの（{} 件。人が書いた宣言の違いに伴うもの。原文は無い）</summary><ul class=\"names\">", generated.len()));
                        for n in generated {
                            b.push_str("<li class=\"x\">");
                            escape_into(&mut b, strip_private(n));
                            b.push_str("</li>");
                        }
                        b.push_str("</ul></details>");
                    }
                    if seen.is_empty() {
                        b.push_str("<p class=\"meta\">人が書いた宣言のうち、違いのあるものは、この要件の命題からの依存には見つかっていない。</p>");
                    }
                    self.link_change(&mut b, &key);
                }
                _ => {
                    b.push_str("<h2>影響未確認</h2><p>この要件の記載と命題は、比較対象と同じである。命題が依存する定義を、比較対象と比較できない（どちらかの側で依存情報が得られない）。<strong>変更なしとは扱わない。</strong></p>");
                    self.link_change(&mut b, &key);
                }
            }
            out.push((format!("diff/{}.html", key_file(&key)), self.page_at(&format!("差分 {} {}", r.item.id, r.item.title), root, &self.paths[i], "diff", &b)));
        }
        let mut done: BTreeSet<Key> = BTreeSet::new();
        for l in &df.removed {
            let key = l.item.key();
            if !done.insert(key.clone()) {
                continue;
            }
            let mut b = String::new();
            self.diff_head(&mut b, &l.item, "removed", None);
            b.push_str(DIFF_BAR);
            b.push_str("<h2>作者の記載</h2>");
            text_diff(&mut b, &self.listed_text(l), "", "比較対象", "現在は無い");
            b.push_str("<h2>命題</h2>");
            for n in &l.names {
                self.one_sided(&mut b, root, n, true);
            }
            self.link_change(&mut b, &key);
            let here = format!("diff/removed--{}.html", key_file(&key));
            out.push((here.clone(), self.page_at(&format!("差分 {} {}", l.item.id, l.item.title), root, &here, "diff", &b)));
        }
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

const ABOUT: &str = r##"<h1>読み方</h1>
<p class="lead">このカタログは、Lean で書かれた形式仕様を、業務の目的から要件、命題、定義までたどって読めるように、機械的に並べたものである。</p>
<h2>たどり方</h2>
<ul>
<li><strong>概要</strong>: プロジェクトの説明、検証対象（最終テーブル・ビュー）、要件の索引。</li>
<li><strong>目的</strong>: 目的 → 目標 → 要件のツリー（作者が定義した場合）。どの目的にも挙げられていない要件、要件のない目的もここに出る。</li>
<li><strong>検証対象のページ</strong>: その最終テーブルの要件、関連する目的、他の検証対象と共有する定義。</li>
<li><strong>要件のページ</strong>: 目的・対象・保証の一覧・適用範囲・保証対象外が先頭にあり、続いて保証ごとに、それを直接述べる Lean 命題がある。</li>
<li><strong>定義と依存</strong>: 定義ごとに、それに依存する要件と、前後の定義。</li>
<li><strong>差分</strong>: 比較対象を指定して生成したとき、何が違うか。</li>
<li>同じ ID の要件が別の検証対象にあっても、別の要件として扱う（索引・検証対象・ID の組で区別する）。</li>
</ul>
<h2>三つの関係は別のもの</h2>
<ul>
<li><strong>目的のツリー</strong>: 要件が何のためにあるか。作者が書いた整理であり、論理的な関係ではない。</li>
<li><strong>検証対象</strong>: 要件がどの最終テーブルについてのものか。データの流れ（どのテーブルがどのテーブルから作られるか）は、このカタログは示さない。</li>
<li><strong>Lean の依存関係</strong>: 命題や定義が、どの定義を参照しているか。Lean の環境から機械的に読み取ったもの。</li>
</ul>
<h2>何が正本か</h2>
<ul>
<li>正本は Lean の原文だけ。各命題の「詳細」を開くと、書かれたとおりの文が読める。</li>
<li>命題の表示（対象・前提・結論）は、Lean が原文を解釈した結果を、Lean 自身の印字機能がふだんの表記で書いたもの。名前の前半の省略、暗黙の引数の省略、演算子や <code>x.field</code> の表記は Lean の標準の規則による。プロジェクトが独自に定義した記法は使わず、関数の適用として表示する。AI による翻訳・要約・解釈は一切含まない。</li>
<li>題名・目的・対象・保証の題名・適用範囲・保証対象外・目的のツリー・検証対象の説明・docstring は、作者が Lean に書いた文をそのまま表示している。これらは命題を理解するための説明であり、独立した要件の正本ではない。<strong>説明と Lean 命題の意味が一致することは、機械的には保証されていない</strong>（独立したレビューと人の判断の対象である）。</li>
<li>「記載なし」は、作者が書いていないことを示す。Flowtract は推測で補わない。</li>
</ul>
<h2>命題の読み方</h2>
<table><tbody>
<tr><td class="n">対象</td><td>命題が「すべての … について」と述べる変数と、その型。<code>(s : Sources)</code> は「型 Sources の任意の s」。<code>{x : T}</code> は、Lean が文脈から補う変数。</td></tr>
<tr><td class="n">前提</td><td>結論が成り立つための条件。前提が成り立たない場合について、命題は何も述べない。</td></tr>
<tr><td class="n">結論</td><td>前提がすべて成り立つときに成り立つこと。複数行のときは、そのすべて。</td></tr>
<tr><td class="n x">∀ x, P ／ ∃ x, P</td><td>すべての x について P ／ P を満たす x が存在する</td></tr>
<tr><td class="n x">A → B</td><td>A ならば B</td></tr>
<tr><td class="n x">A ∧ B ／ A ∨ B ／ ¬A ／ A ↔ B</td><td>かつ ／ または ／ でない ／ 同値</td></tr>
<tr><td class="n x">a = b ／ a ≠ b ／ a ≤ b ／ a ∈ l</td><td>等しい ／ 等しくない ／ 順序 ／ l に含まれる</td></tr>
<tr><td class="n x">fun x => e</td><td>x を受け取って e を返す関数</td></tr>
<tr><td class="n x">f a b ／ x.f</td><td>関数 f に a と b を与えた結果 ／ x の項目 f、または x に関数 f を適用した結果</td></tr>
</tbody></table>
<ul>
<li>命題の中の青い名前は、定義へのリンク。「ここに出てくる定義」を開くと、ページを移らずに定義の説明と原文を確認できる。</li>
<li>「詳細」には、Lean の原文、入れ子の論理構造（∀・→・∧ などの及ぶ範囲を枠で示したもの）、推移的に依存する宣言、証明が依存する公理、完全な形式へのリンク、内容の識別子がある。</li>
<li>何も省略しない形は「完全な形式」にある。束縛変数の位置、束縛の種類、リテラルの種類、宇宙レベルを含み、そこから項が一意に復元できる。</li>
</ul>
<h2>差分の読み方</h2>
<ul>
<li>差分は、生成時に指定された比較対象（古い側）と、このカタログ（新しい側）を比べたもの。Flowtract は過去の版を保存しない。比較対象が無ければ差分は無い。</li>
<li><strong>追加・削除・変更</strong>: 要件そのもの（記載、または命題）が違う。<strong>影響の可能性</strong>: 要件そのものは同じで、命題が依存する定義が違う。<strong>影響未確認</strong>: 依存関係を比較できない（変更なしではない）。</li>
<li>原文の差分は、左右に並べる表示と 1 列の表示を切り替えられる。削除された行は「−」と赤、追加された行は「+」と緑、行の中で違う部分は下線と太字で示す。変更のない行は折りたたまれており、開ける。</li>
<li>「何が違うか」は、Lean が解釈した項を比べて、違いのある部分（変数・前提・結論・定義の内容など）を示す。内容の識別子が同じで原文だけが違う場合は、文言だけの違いとして分けて示す。</li>
<li><strong>構造が違うことは、意味が変わったことの証明ではない。違いが見つからないことは、意味が同じであることの証明ではない。</strong>差分の表示は、レビューの補助であり、差分検証・同値検証（証明による保証）とは別のものである。</li>
<li>影響の可能性には、原因の定義と、要件の命題からその定義までの参照の経路を示す。依存していることは、影響があることの証明ではない。</li>
</ul>
<h2>このカタログが示さないこと</h2>
<ul>
<li>要件が正しい要件かどうか、形式化が意図に忠実かどうか、必要な要件が漏れていないかどうか、目的が達成されたかどうか。これらは人が判断する。件数は、達成率や網羅率ではない。</li>
<li>承認・レビューの状態。Flowtract は承認を扱わない。</li>
<li>証明の再検査と、検証の結果。定理は、コンパイル済みの Lean 環境に証明つきで登録されているものを表示している。定義として書かれた命題（<code>def … : Prop</code>）は、成り立つことが示されたものではない。</li>
<li>取得できなかった情報は「表示できなかったもの」に挙げ、推測で補わない。依存情報が得られないことを、依存が無いこととして扱わない。</li>
</ul>
<h2>内容の識別子</h2>
<p>各宣言の「内容の識別子」は、名前・種別・型・内容（定義の本体、型のコンストラクタ）から計算した SHA-256。原文の書き方やコメントは含まないので、文言だけの変更では変わらない。定理の証明は、文の意味の一部ではないので含まない。外部ライブラリの宣言は、型とライブラリの版から計算する。</p>
"##;

/// All files of the catalog: relative path and content.
pub fn render(d: &Display, opts: &Options) -> Vec<(String, String)> {
    let mut cx = Ctx::new(d, opts);
    cx.side = cx.sidebar(opts);
    let mut out = Vec::new();
    out.push(("index.html".to_string(), cx.index_page(opts)));
    out.push(("goals.html".to_string(), cx.goals_page()));
    out.push(("reqs.html".to_string(), cx.reqs_page(opts)));
    out.push(("deps.html".to_string(), cx.deps_page()));
    out.push(("modules.html".to_string(), cx.modules_page()));
    out.push(("declarations.html".to_string(), cx.declarations_page()));
    out.push(("external.html".to_string(), cx.external_page()));
    out.push(("diff.html".to_string(), cx.diff_page(opts)));
    out.push(("diagnostics.html".to_string(), cx.diagnostics_page()));
    out.push(("about.html".to_string(), cx.about_page(opts)));
    if d.compared && d.diff.is_some() {
        out.push(("diff/decls.html".to_string(), cx.diff_decls_page()));
        cx.diff_req_pages(&mut out);
    }
    let mut seen = BTreeSet::new();
    for t in &d.targets {
        // a second description of the same target is reported as a problem
        if seen.insert(t.name.as_str()) {
            out.push((Ctx::target_path(&t.name), cx.target_page(t)));
        }
    }
    for (i, r) in d.requirements.iter().enumerate() {
        // the neighbours in the same index and verification target, in the order of the index
        let same = |x: &Requirement| x.item.group == r.item.group && x.item.target == r.item.target;
        let prev = (0..i).rev().find(|j| same(&d.requirements[*j]));
        let next = (i + 1..d.requirements.len()).find(|j| same(&d.requirements[*j]));
        out.push((cx.paths[i].clone(), cx.req_page(i, opts, prev, next)));
    }
    for m in &d.modules {
        cx.module_pages(m, &mut out);
    }
    out
}

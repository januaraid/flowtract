//! I/O shell of Flowtract: command line, files, processes.
//!
//! `docs` generates the catalog data of one project. The display model is computed by
//! the Lean generator (`flowtract-model`), which runs the definitions of the formal
//! specification; this crate starts it, reads the model and writes the parts
//! `flowtract-core` regroups it into. `docs-site` assembles catalog data of several
//! projects into a site; it reads generated data only and runs nothing. `read` (module
//! `read`) hands compiled artifacts of Dataform or dbt to the Lean reader
//! (`flowtract-read`) and reports its answer; what it does and its trust boundary are
//! stated there.
//!
//! Trust boundary of `docs`: running the generator means letting the Lean runtime load the compiled
//! modules of the project given. This program provides no sandbox and does not restrict
//! what Lean code of the project can do when it is built or loaded, and it claims no
//! isolation. Running it only
//! on trusted projects, or inside an isolation prepared by the user or their organization,
//! is the user's responsibility; the usage text (`TRUST_BOUNDARY`) says so. Resource
//! limits (`--time-limit`, `--memory-limit` of the specification) are not enforced by this
//! version; `docs` refuses the options, never silently accepts them (the options of `read`
//! are not judged here at all: the reader decides them). What this program itself does is unchanged: it never
//! writes to its inputs, writes only into the named output directory, replaces an earlier
//! catalog only on request, and makes no network access. `read` writes no file at all.

use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;

use flowtract_core::{catalog, manifest, site, value};

pub mod read;
mod bounded;
pub mod translate;
pub use read::{read, read_input, READ_BOUNDARY};
pub use translate::{translate, Tools, TRANSLATE_BOUNDARY};

/// Outcome of an operation; `exit_code` as in `Flowtract.Cli.exitCode`.
///
/// `Failed` is a failure of Flowtract's own processing (`Outcome.failed` of the
/// specification, exit code 5). It is used only where the failure is unambiguously not a
/// matter of the input: the model generator could not be started, reported a failure of
/// its own processing (its exit code 5), ended without an exit code or with a code it does
/// not define, the model it reported as written cannot be read, cannot be parsed or has
/// not the form of a display model of this version (the model is the generator's own
/// output), a worker thread failed, or writing into the prepared output directory failed.
/// Everything else that is not a usage error stays `Input`; where the cause cannot be
/// told (for example a generator that is not where it is expected), it is `Input` too.
/// Catalog data given to `docs-site` is input: malformed data there is `Input`.
///
/// A required toolchain that is not installed is a problem of the execution environment
/// and is `Failed` (exit code 5; owner decision 2026-12-12, fifth directive), whichever
/// file names the toolchain: the generator is started in the project directory, so that
/// the toolchain the project names is the one used; if that toolchain is not installed
/// (for example a `lean-toolchain` file naming a version that is not there), the generator
/// cannot locate the Lean toolchain and reports its exit code 5, as for a missing Lean
/// installation.
///
/// `Answered` is the outcome of `read`: the Lean reader computed the outcome and its exit
/// code (`Cli.exitCode`: 0 delivered, 2 wrong use, 3 input not usable, 4 unsupported), and
/// this program passes both on unchanged; `text` is the answer, printed on standard output
/// whatever the code. For `read`, a reader that cannot be started (also one that is not
/// where it is expected), ends with a status other than 0 or does not answer in the form
/// of this version is `Failed`: the reader is a part of Flowtract, and nothing was said
/// about the input.
#[derive(Debug)]
pub enum Outcome {
    Delivered(String),
    Usage(String),
    Input(String),
    Failed(String),
    Answered { code: i32, text: String },
    /// The outcome of `translate`: the Lean translator decided the exit code and both texts, which are
    /// printed as they are (nothing added, no line end).
    Final { code: i32, stdout: Option<String>, stderr: String },
}

pub fn exit_code(o: &Outcome) -> i32 {
    match o {
        Outcome::Delivered(_) => 0,
        Outcome::Usage(_) => 2,
        Outcome::Input(_) => 3,
        Outcome::Failed(_) => 5,
        Outcome::Answered { code, .. } | Outcome::Final { code, .. } => *code,
    }
}

/// The trust boundary of `docs`, as stated in the usage text.
pub const TRUST_BOUNDARY: &str = "Trust boundary: generating the catalog runs the model generator, which loads the compiled Lean modules of the project given. Flowtract provides no sandbox and does not restrict what Lean code of the project can do when it is built or loaded. Run it only on projects you trust, or inside an isolation that you or your organization prepare.";

#[derive(Debug, Default)]
pub struct DocsArgs {
    pub requirements: Option<PathBuf>,
    pub out: Option<PathBuf>,
    pub baseline: Option<PathBuf>,
    pub overwrite: bool,
}

/// Options of `docs`. `extra`: options only the caller knows, each taking one value.
pub fn parse_docs(args: &[String], extra: &[&str]) -> Result<(DocsArgs, Vec<(String, String)>), Outcome> {
    let mut a = DocsArgs::default();
    let mut rest = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let key = args[i].as_str();
        let Some(value) = args.get(i + 1) else {
            return Err(Outcome::Usage(format!("option {} needs a value", key)));
        };
        let dup = |set: bool| if set { Err(Outcome::Usage(format!("option {} is given twice", key))) } else { Ok(()) };
        match key {
            "--requirements" => {
                dup(a.requirements.is_some())?;
                a.requirements = Some(PathBuf::from(value));
            }
            "--out" => {
                dup(a.out.is_some())?;
                a.out = Some(PathBuf::from(value));
            }
            "--baseline" => {
                dup(a.baseline.is_some())?;
                a.baseline = Some(PathBuf::from(value));
            }
            "--overwrite" => {
                if value != "yes" {
                    return Err(Outcome::Usage("--overwrite takes the value yes".into()));
                }
                dup(a.overwrite)?;
                a.overwrite = true;
            }
            "--results" | "--project" | "--framework" => {
                return Err(Outcome::Input(format!(
                    "option {} is not available in this version: the catalog of a Lean project is generated without verification results and without a data-pipeline project",
                    key
                )));
            }
            // Options of `docs` in the specification (`Flowtract.Cli`). This version enforces
            // no resource limit, so a limit is refused rather than accepted and ignored.
            "--time-limit" | "--memory-limit" => {
                return Err(Outcome::Input(format!(
                    "option {} is not available in this version: resource limits are not enforced by this version, so no limit can be requested (limit the process from outside if one is needed)",
                    key
                )));
            }
            k if extra.contains(&k) => {
                if rest.iter().any(|(x, _): &(String, String)| x == k) {
                    return Err(Outcome::Usage(format!("option {} is given twice", k)));
                }
                rest.push((k.to_string(), value.clone()));
            }
            k => return Err(Outcome::Usage(format!("unknown option {}", k))),
        }
        i += 2;
    }
    if a.requirements.is_none() || a.out.is_none() {
        return Err(Outcome::Usage(format!("docs needs --requirements <dir> and --out <dir>. {}", TRUST_BOUNDARY)));
    }
    Ok((a, rest))
}

const MARKER: &str = ".flowtract-catalog";
const MODEL: &str = ".flowtract-model.json";

fn input<T>(r: std::io::Result<T>, what: &str, p: &Path) -> Result<T, Outcome> {
    r.map_err(|e| Outcome::Input(format!("{} {}: {}", what, p.display(), e)))
}

/// An I/O error of Flowtract's own processing, after the inputs were accepted.
fn failed<T>(r: std::io::Result<T>, what: &str, p: &Path) -> Result<T, Outcome> {
    r.map_err(|e| Outcome::Failed(format!("{} {}: {}", what, p.display(), e)))
}

pub(crate) struct Project {
    pub(crate) dir: PathBuf,
    pub(crate) manifest: manifest::Manifest,
    pub(crate) lib: PathBuf,
    pub(crate) src: PathBuf,
}

pub(crate) fn project(dir: &Path) -> Result<Project, Outcome> {
    // messages name the directory as the caller wrote it, never the resolved path (which the caller did
    // not write and which shows more of the machine than the caller named)
    let typed = dir;
    let dir = input(dir.canonicalize(), "requirements directory", typed)?;
    let text = input(fs::read_to_string(dir.join("flowtract.toml")), "manifest", &typed.join("flowtract.toml"))?;
    let m = manifest::parse(&text).map_err(Outcome::Input)?;
    let sub = |rel: &str, what: &str| -> Result<PathBuf, Outcome> {
        let p = input(dir.join(rel).canonicalize(), what, &typed.join(rel))?;
        if !p.starts_with(&dir) {
            return Err(Outcome::Input(format!("{} {} is outside the requirements directory", what, typed.join(rel).display())));
        }
        Ok(p)
    };
    let lib = sub(&m.lib, "compiled modules")?;
    let src = sub(&m.src, "sources")?;
    Ok(Project { dir, manifest: m, lib, src })
}

/// A path as the user writes it (without the long-path prefix of Windows).
pub(crate) fn shown(p: &Path) -> String {
    let s = p.display().to_string();
    s.strip_prefix(r"\\?\").map(str::to_string).unwrap_or(s)
}

/// The output directory, ready to be written: new, empty, or a catalog written earlier
/// that the invocation allows to replace. Never a directory with other content, and
/// never a directory that is or contains an input.
fn prepare_out(out: &Path, overwrite: bool, inputs: &[&Path]) -> Result<PathBuf, Outcome> {
    // Where the output would be, before anything is created: the nearest existing
    // ancestor, resolved, and the rest of the path below it.
    {
        let mut base = out.to_path_buf();
        let mut rest: Vec<std::ffi::OsString> = Vec::new();
        while !base.exists() {
            match (base.file_name().map(|n| n.to_os_string()), base.parent().map(|p| p.to_path_buf())) {
                (Some(n), Some(p)) => {
                    rest.push(n);
                    base = if p.as_os_str().is_empty() { PathBuf::from(".") } else { p };
                }
                _ => return Err(Outcome::Input(format!("output directory {} cannot be located", out.display()))),
            }
        }
        let mut at = input(base.canonicalize(), "output directory", &base)?;
        for n in rest.iter().rev() {
            if n == ".." || n == "." {
                return Err(Outcome::Input(format!("output directory {} cannot be located", out.display())));
            }
            at.push(n);
        }
        for i in inputs {
            if at.starts_with(i) {
                return Err(Outcome::Input(format!(
                    "output directory {} is inside an input directory {}: inputs are never written",
                    shown(&at),
                    shown(i)
                )));
            }
        }
    }
    if out.exists() {
        let canon = input(out.canonicalize(), "output directory", out)?;
        for i in inputs {
            if i.starts_with(&canon) {
                return Err(Outcome::Input(format!(
                    "output directory {} is or contains an input directory {}",
                    shown(&canon),
                    shown(i)
                )));
            }
        }
        if !canon.is_dir() {
            return Err(Outcome::Input(format!("output {} exists and is not a directory", shown(&canon))));
        }
        let empty = input(fs::read_dir(&canon), "output directory", &canon)?.next().is_none();
        if !empty {
            let marker = canon.join(MARKER);
            let Ok(list) = fs::read_to_string(&marker) else {
                return Err(Outcome::Input(format!(
                    "output directory {} exists, is not empty and is not a catalog written by flowtract: nothing is written into it",
                    shown(&canon)
                )));
            };
            if !overwrite {
                return Err(Outcome::Input(format!(
                    "output directory {} already holds a catalog; replace it with --overwrite yes",
                    shown(&canon)
                )));
            }
            // remove exactly the files the earlier run wrote
            for rel in list.lines().filter(|l| !l.is_empty()) {
                let rel = Path::new(rel);
                if rel.is_absolute() || rel.components().any(|c| !matches!(c, std::path::Component::Normal(_))) {
                    return Err(Outcome::Input(format!("the record of the earlier catalog names an unexpected path: {}", rel.display())));
                }
                let _ = fs::remove_file(canon.join(rel));
            }
            let _ = fs::remove_file(&marker);
        }
        Ok(canon)
    } else {
        input(fs::create_dir_all(out), "output directory", out)?;
        input(out.canonicalize(), "output directory", out)
    }
}

fn json_str(s: &str) -> String {
    let mut o = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            '\r' => o.push_str("\\r"),
            '\t' => o.push_str("\\t"),
            c if (c as u32) < 0x20 => o.push_str(&format!("\\u{:04x}", c as u32)),
            c => o.push(c),
        }
    }
    o.push('"');
    o
}

/// Labels under which the caller identifies what the catalog is made from. They are
/// shown as given and decide nothing.
#[derive(Debug, Default)]
pub struct Labels {
    pub revision: Option<String>,
    pub baseline_revision: Option<String>,
}

fn label(name: &str, v: &Option<String>) -> Result<String, Outcome> {
    match v {
        None => Ok(String::new()),
        Some(s) if !s.is_empty() && s.len() <= 100 && s.chars().all(|c| c.is_ascii_graphic()) => Ok(s.clone()),
        Some(_) => Err(Outcome::Usage(format!("{} takes 1 to 100 printable ASCII characters without spaces", name))),
    }
}

/// The catalog of the Lean project in `args.requirements`, written to `args.out`.
/// Starts the generator, which loads the compiled Lean modules of the project; nothing
/// here restricts what Lean code of the project can do (see `TRUST_BOUNDARY`).
pub fn docs(args: &DocsArgs, labels: &Labels, generator: &Path) -> Outcome {
    match docs_inner(args, labels, generator) {
        Ok(o) | Err(o) => o,
    }
}

fn docs_inner(args: &DocsArgs, labels: &Labels, generator: &Path) -> Result<Outcome, Outcome> {
    let revision = label("--revision", &labels.revision)?;
    let baseline_revision = label("--baseline-revision", &labels.baseline_revision)?;
    if !baseline_revision.is_empty() && args.baseline.is_none() {
        return Err(Outcome::Usage("--baseline-revision names the revision of the baseline; it needs --baseline <dir>".into()));
    }
    let p = project(args.requirements.as_deref().unwrap())?;
    let baseline = match &args.baseline {
        Some(b) => Some(project(b)?),
        None => None,
    };
    if !generator.is_file() {
        return Err(Outcome::Input(format!("model generator not found: {}", generator.display())));
    }
    let mut inputs: Vec<&Path> = vec![&p.dir];
    if let Some(b) = &baseline {
        inputs.push(&b.dir);
    }
    let out = prepare_out(args.out.as_deref().unwrap(), args.overwrite, &inputs)?;

    // the display model, computed by the Lean definitions
    let model_file = out.join(MODEL);
    // by its full path: a relative one would be resolved differently per platform once
    // the generator is started in another directory
    let generator = input(generator.canonicalize(), "model generator", generator)?;
    let mut cmd = Command::new(&generator);
    // in the project directory, so that the toolchain the project names is the one used
    cmd.current_dir(&p.dir);
    for r in &p.manifest.roots {
        cmd.arg("--root").arg(r);
    }
    for i in &p.manifest.indexes {
        cmd.arg("--index").arg(format!("{}={}", i.constant, i.group));
    }
    if let Some(t) = &p.manifest.targets {
        cmd.arg("--targets").arg(t);
    }
    if let Some(g) = &p.manifest.goals {
        cmd.arg("--goals").arg(g);
    }
    cmd.arg("--lib").arg(&p.lib).arg("--src").arg(&p.src).arg("--out").arg(&model_file);
    if let Some(b) = &baseline {
        cmd.arg("--baseline-lib").arg(&b.lib).arg("--baseline-src").arg(&b.src);
    }
    // the generator exists and the inputs were read: not being able to start it is a
    // failure of the processing
    let run = failed(cmd.output(), "starting the model generator", &generator)?;
    if !run.status.success() {
        let _ = fs::remove_file(&model_file);
        let stderr = String::from_utf8_lossy(&run.stderr).trim().to_string();
        return Err(match run.status.code() {
            // The exit codes `formal/Generator/Main.lean` defines: 3, it could not use the
            // project (modules not loadable, extraction refused, content this version does
            // not write); 2, it refused its arguments, which are built from the manifest.
            Some(c @ (2 | 3)) => Outcome::Input(format!("model generator refused the project (exit {}): {}", c, stderr)),
            // 5: the generator's own processing failed or its environment is missing (Lean
            // toolchain not installed or distribution not loadable, the model not writable,
            // an internal error after the project was read). Not unusable input: a
            // toolchain that is not installed is a problem of the execution environment
            // (decided: exit code 5).
            Some(5) => Outcome::Failed(format!("model generator failed (exit 5): {}", stderr)),
            // Any other code is not one the generator defines (a crash); no code means it
            // was ended from outside.
            Some(c) => Outcome::Failed(format!("model generator ended abnormally (exit {}): {}", c, stderr)),
            None => Outcome::Failed(format!("model generator ended without an exit code: {}", stderr)),
        });
    }
    let text = failed(fs::read_to_string(&model_file), "model", &model_file)?;
    let _ = fs::remove_file(&model_file);

    let id = p.manifest.id.clone().unwrap_or_else(|| p.manifest.roots.first().map(|r| r.to_lowercase().replace('.', "-")).unwrap_or_default());
    let opts = catalog::Options {
        id,
        revision,
        baseline_revision,
        title: p.manifest.title.clone().unwrap_or_else(|| p.manifest.roots.join(", ")),
        about: p.manifest.about.clone().unwrap_or_default(),
        groups: p.manifest.indexes.iter().map(|i| (i.group.clone(), i.title.clone().unwrap_or_else(|| i.group.clone()))).collect(),
        made: vec![
            ("generator".into(), "flowtract-model".into()),
            ("compared".into(), if baseline.is_some() { "yes".into() } else { "no".into() }),
        ],
    };
    let worker = std::thread::Builder::new().stack_size(1 << 28).spawn(move || {
        let model = value::parse(&text)?;
        catalog::split(model, &opts)
    });
    let files = match worker.map(|h| h.join()) {
        Ok(Ok(Ok(v))) => v,
        // the model is the output of the generator, which reported it as written: a model
        // that cannot be parsed or has not the expected form is a failure of the
        // processing, not of the project given
        Ok(Ok(Err(e))) => return Err(Outcome::Failed(format!("the model written by the generator is malformed: {}", e))),
        _ => return Err(Outcome::Failed("reading the model failed: the worker thread did not end normally".into())),
    };
    let bytes = write_all(&out, &files)?;
    Ok(Outcome::Delivered(format!(
        "{{\"operation\":\"docs\",\"outcome\":\"delivered\",\"out\":{},\"entry\":{},\"files\":{},\"bytes\":{},\"compared\":{}}}",
        json_str(&shown(&out)),
        json_str(&shown(&out.join("catalog.json"))),
        files.len(),
        bytes,
        baseline.is_some()
    )))
}

/// Writes the files into the prepared output directory and records their names. The
/// inputs were accepted and the directory was prepared: an error here is a failure of
/// the processing (exit code 5), and the directory may then hold an incomplete catalog
/// without the record of its files.
fn write_all(out: &Path, files: &[(String, String)]) -> Result<usize, Outcome> {
    let mut list = String::new();
    let mut bytes = 0usize;
    for (rel, content) in files {
        let path = out.join(rel);
        if let Some(dir) = path.parent() {
            failed(fs::create_dir_all(dir), "output directory", dir)?;
        }
        // create, never replace: what was there before has been removed, by name
        let mut f = failed(fs::OpenOptions::new().write(true).create_new(true).open(&path), "output file", &path)?;
        failed(f.write_all(content.as_bytes()), "output file", &path)?;
        bytes += content.len();
        list.push_str(rel);
        list.push('\n');
    }
    let marker = out.join(MARKER);
    failed(fs::write(&marker, &list), "record of the output", &marker)?;
    Ok(bytes)
}

#[derive(Debug, Default)]
pub struct SiteArgs {
    pub catalogs: Option<PathBuf>,
    pub out: Option<PathBuf>,
    pub overwrite: bool,
}

pub fn parse_site(args: &[String]) -> Result<SiteArgs, Outcome> {
    let mut a = SiteArgs::default();
    let mut i = 0;
    while i < args.len() {
        let key = args[i].as_str();
        let Some(value) = args.get(i + 1) else {
            return Err(Outcome::Usage(format!("option {} needs a value", key)));
        };
        let dup = |set: bool| if set { Err(Outcome::Usage(format!("option {} is given twice", key))) } else { Ok(()) };
        match key {
            "--catalogs" => {
                dup(a.catalogs.is_some())?;
                a.catalogs = Some(PathBuf::from(value));
            }
            "--out" => {
                dup(a.out.is_some())?;
                a.out = Some(PathBuf::from(value));
            }
            "--overwrite" => {
                if value != "yes" {
                    return Err(Outcome::Usage("--overwrite takes the value yes".into()));
                }
                dup(a.overwrite)?;
                a.overwrite = true;
            }
            k => return Err(Outcome::Usage(format!("unknown option {}", k))),
        }
        i += 2;
    }
    if a.catalogs.is_none() || a.out.is_none() {
        return Err(Outcome::Usage("docs-site needs --catalogs <dir> and --out <dir>".into()));
    }
    Ok(a)
}

/// The name of the self-contained page in the output directory.
pub const SINGLE: &str = "flowtract-catalog.html";

/// The self-contained page from the catalog data in the subdirectories of `args.catalogs`. Reads
/// generated data only: no Lean code is loaded or run, nothing is published.
pub fn docs_site(args: &SiteArgs) -> Outcome {
    match docs_site_inner(args) {
        Ok(o) | Err(o) => o,
    }
}

fn docs_site_inner(args: &SiteArgs) -> Result<Outcome, Outcome> {
    let root = args.catalogs.as_deref().unwrap();
    let root = input(root.canonicalize(), "catalogs directory", root)?;
    let mut dirs: Vec<PathBuf> = Vec::new();
    for e in input(fs::read_dir(&root), "catalogs directory", &root)? {
        let e = input(e, "catalogs directory", &root)?;
        let p = e.path();
        if p.is_dir() {
            dirs.push(p);
        }
    }
    dirs.sort();
    if dirs.is_empty() {
        return Err(Outcome::Input(format!("no catalog data in {}: a subdirectory per project is expected", shown(&root))));
    }
    let mut projects = Vec::new();
    for d in &dirs {
        // exactly the files the earlier `docs` run recorded
        let marker = d.join(MARKER);
        let list = fs::read_to_string(&marker).map_err(|_| {
            Outcome::Input(format!("{} is not catalog data written by flowtract docs", shown(d)))
        })?;
        let mut files = Vec::new();
        for rel in list.lines().filter(|l| !l.is_empty()) {
            let r = Path::new(rel);
            if r.is_absolute() || r.components().any(|c| !matches!(c, std::path::Component::Normal(_))) {
                return Err(Outcome::Input(format!("the record of {} names an unexpected path: {}", shown(d), rel)));
            }
            let f = d.join(r);
            files.push((rel.to_string(), input(fs::read_to_string(&f), "catalog data", &f)?));
        }
        projects.push(site::Project { files });
    }
    let out = prepare_out(args.out.as_deref().unwrap(), args.overwrite, &[&root])?;
    let worker = std::thread::Builder::new().stack_size(1 << 28).spawn(move || site::assemble(&projects));
    let s = match worker.map(|h| h.join()) {
        Ok(Ok(Ok(v))) => v,
        Ok(Ok(Err(e))) => return Err(Outcome::Input(e)),
        _ => return Err(Outcome::Failed("assembling the page failed: the worker thread did not end normally".into())),
    };
    let (projects, parts, plain) = (s.projects, s.parts, s.plain);
    let bytes = write_all(&out, &[(SINGLE.to_string(), s.single)])?;
    Ok(Outcome::Delivered(format!(
        "{{\"operation\":\"docs-site\",\"outcome\":\"delivered\",\"out\":{},\"page\":{},\"projects\":{},\"parts\":{},\"dataBytes\":{},\"pageBytes\":{}}}",
        json_str(&shown(&out)),
        json_str(&shown(&out.join(SINGLE))),
        projects,
        parts,
        plain,
        bytes
    )))
}

/// Prints the outcome (result on standard output, messages on standard error) and
/// gives the exit code.
pub fn finish(o: Outcome) -> i32 {
    let code = exit_code(&o);
    match o {
        Outcome::Delivered(json) => println!("{}", json),
        Outcome::Answered { text, .. } => println!("{}", text),
        Outcome::Final { stdout, stderr, .. } => {
            // verbatim; a text that cannot be written (a closed pipe) is not reported a second time
            let _ = std::io::stdout().write_all(stdout.unwrap_or_default().as_bytes());
            let _ = std::io::stderr().write_all(stderr.as_bytes());
        }
        Outcome::Usage(m) => eprintln!("{{\"outcome\":\"usage\",\"message\":{}}}", json_str(&m)),
        Outcome::Input(m) => eprintln!("{{\"outcome\":\"input\",\"message\":{}}}", json_str(&m)),
        Outcome::Failed(m) => eprintln!("{{\"outcome\":\"failed\",\"message\":{}}}", json_str(&m)),
    }
    code
}

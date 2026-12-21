//! The places `docs` reads of a Lean project: computed once (`Places::of`), and used both by what reads them
//! (the model generator and the verifier are given the directories of these lists; `area::present_files` lists
//! the directories in `whole`) and by what keeps the output out of them (`Places::inputs`). So a place cannot be
//! read and be missing among the inputs, as far as this program names it. Not named by this program, and not seen
//! here: a file a directory of these leads to by a link further inside.
//!
//! `verify`, `check`, `instruct` and `translate` read a copy: there the same list is what the copy was made of
//! (`output::Inputs::add_packages`).

use std::path::{Path, PathBuf};

use flowtract_core::value::{self, Value};

use crate::area::{self, SourcePlace};
use crate::output::Read;
use crate::translate::located;
use crate::{shown, Project};

pub(crate) struct Places {
    /// The directories of the packages `lake-manifest.json` names, as it places them.
    pub(crate) packages: Vec<PathBuf>,
    /// The directories of the compiled modules of the packages `lake-manifest.json` names, where lake builds them
    /// by default, if they are there.
    pub(crate) package_libs: Vec<PathBuf>,
    /// With `--results`: the directories all files of which are read, and why their list is not complete.
    pub(crate) whole: Option<(Vec<SourcePlace>, Option<String>)>,
    inputs: Vec<Read>,
}

impl Places {
    /// `results`: the saved results are shown (`--results`). Then the whole project and the packages it requires by
    /// a local path are read, to compare them with what the results recorded. Nothing of a baseline is compared in
    /// this way; the same places of it are kept free of the output all the same, so that the rule is one for both
    /// projects.
    pub(crate) fn of(p: &Project, baseline: bool, results: bool) -> Places {
        let typed = shown(&p.typed);
        let packages = package_dirs(&p.dir);
        let package_libs = packages.iter().map(|d| d.join(".lake/build/lib/lean")).filter(|d| d.is_dir()).collect::<Vec<_>>();
        let whole = results.then(|| area::source_places(&p.dir));
        let mut inputs = Vec::new();
        let mut add = |place: PathBuf, what: String| inputs.extend(located(&place).map(|at| Read { at, what }));
        if let Some((places, _)) = &whole {
            for place in places {
                let which = if place.label == area::PROJECT_PLACE { format!("the Lean project {}", typed) } else { format!("the {}, which the Lean project {} requires by a local path", place.label, typed) };
                let why = if baseline { "with --results the output is put neither into the project nor into the baseline" } else { "with --results all its files are read, to compare them with what the saved results recorded" };
                add(place.dir.clone(), format!("{} ({})", which, why));
            }
        }
        for file in ["flowtract.toml", "lake-manifest.json"] {
            add(p.dir.join(file), format!("{} of the Lean project {}", file, typed));
        }
        add(p.lib.clone(), format!("the compiled modules of the Lean project {}", typed));
        // the generator reads the source of every module below a root: `<src>/A/B.lean` and what is below `<src>/A/B`
        for root in &p.manifest.roots {
            let at = p.src.join(root.replace('.', "/"));
            add(at.with_extension("lean"), format!("the source of the module {} of the Lean project {}", root, typed));
            add(at, format!("the sources of the modules below {} of the Lean project {}", root, typed));
        }
        for lib in &package_libs {
            add(lib.clone(), format!("the compiled modules of a package the Lean project {} requires", typed));
        }
        Places { packages, package_libs, whole, inputs }
    }

    /// Every place, as an input of the run.
    pub(crate) fn inputs(&self) -> impl Iterator<Item = Read> + '_ {
        self.inputs.iter().cloned()
    }
}

/// The catalog shows a project as it was built and builds nothing, so the compiled modules of the packages are
/// used as found; a manifest that is missing or cannot be read names none, and a module that is then not found
/// is reported by the generator.
fn package_dirs(project: &Path) -> Vec<PathBuf> {
    let Some(m) = std::fs::read_to_string(project.join("lake-manifest.json")).ok().and_then(|t| value::parse(&t).ok()) else {
        return Vec::new();
    };
    let text = |v: &Value, k: &str| v.get(k).and_then(Value::str).map(str::to_string);
    let fetched = text(&m, "packagesDir").unwrap_or_else(|| ".lake/packages".into());
    m.get("packages")
        .map(Value::arr)
        .unwrap_or(&[])
        .iter()
        .filter_map(|p| match text(p, "type").as_deref() {
            Some("path") => Some(project.join(text(p, "dir")?)),
            Some("git") => {
                let dir = project.join(&fetched).join(text(p, "name")?.trim_matches(|c| c == '\u{ab}' || c == '\u{bb}'));
                Some(match text(p, "subDir") {
                    Some(s) => dir.join(s),
                    None => dir,
                })
            }
            _ => None,
        })
        .collect()
}

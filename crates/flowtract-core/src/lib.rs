//! Pure core of Flowtract's catalog tooling.
//!
//! The display model is computed by the Lean definitions of the formal specification
//! (`Flowtract.Catalog.display`) and arrives here as JSON. This crate regroups it into
//! the parts of the catalog data of a project (`catalog`) and assembles catalog data of
//! several projects into a site and into one self-contained page (`site`). It decides
//! nothing about content: no resolution of names, no traversal of dependencies, no
//! judgement of differences. It performs no I/O.

pub mod catalog;
pub mod manifest;
pub mod sha256;
pub mod site;
pub mod textdiff;
pub mod value;

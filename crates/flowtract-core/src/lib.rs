//! Pure core of Flowtract's catalog renderer.
//!
//! The display model is computed by the Lean definitions of the formal specification
//! (`Flowtract.Catalog.display`) and arrives here as JSON. This crate reads it and turns
//! it into HTML. It decides nothing about content: no resolution of names, no traversal
//! of dependencies, no comparison. It performs no I/O.

pub mod expr;
pub mod html;
pub mod json;
pub mod manifest;
pub mod markdown;
pub mod model;
pub mod render;
pub mod sha256;
pub mod textdiff;

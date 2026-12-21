# Flowtract Lean package 0.1.0-dev.4

This tree is the Lean package `flowtract-formal` (the formal specification of Flowtract, library `Flowtract`) of the
release `v0.1.0-dev.4`, generated mechanically from the commit `69fa90a278b2b7b81e533486c816622e259be6ce` of
https://github.com/januaraid/flowtract by `scripts/lean_package_tag.py`. It is not edited by hand: the development repository is the
source, and the same source commit gives the same commit of this package.

Require it from a Lean project (`lakefile.toml`); `lake update` pins the commit in `lake-manifest.json`:

```toml
[[require]]
name = "flowtract-formal"
git = "https://github.com/januaraid/flowtract"
rev = "lean-v0.1.0-dev.4"
```

Use the package of the release of the `flowtract` executable you run: a project built against another version
of this package is refused by `flowtract verify`. Lean toolchain: `leanprover/lean4:v4.36.0`.

Licence: Apache License 2.0 (`LICENSE`, `NOTICE`). Documentation: the README of the source commit.

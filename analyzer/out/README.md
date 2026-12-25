# The analyzer module, for development sessions only

This branch hands the pinned build of the SQL analyzer to development sessions that cannot build it. It is never merged into `main` and is no release.

- `flowtract_analyzer.wasm`, `flowtract_analyzer.desc`: Flowtract's own WebAssembly build of the official GoogleSQL source, with a bridge and patches of this repository. Google neither made nor checked this build. How it is made: `analyzer/README.md`.
- Check before use: `cd analyzer/out && sha256sum -c ../bundle.sha256`.
- Licences and notices of what the module contains: `analyzer/THIRD-PARTY-NOTICES.md` and `analyzer/LICENSES/`. Flowtract itself: `LICENSE`.

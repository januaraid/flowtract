# What viewer/build.py needs besides this repository and the toolchain of formal/lean-toolchain; read by the workflow
# catalog.yml and by hand. The source of Lean is checked by build.py against the commit of the toolchain.
WASI_SDK_URL=https://github.com/WebAssembly/wasi-sdk/releases/download/wasi-sdk-35/wasi-sdk-35.0-x86_64-linux.tar.gz
WASI_SDK_SHA256=92848e3c1e3ba924d88489232ab916af7e7ff143ae9dd5f0e437ee0ba4e88d72
LEAN_SOURCE=https://github.com/leanprover/lean4

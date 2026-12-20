# Native Chroma C ABI Dependency Contract

Optional in-process vector storage integration backed by the pinned upstream
Chroma `1.5.9` Rust `Frontend` (`11f3c7435e71024aa0a2b53710a28d3289d922d1`,
`hnswlib v0.8.2` `6868102b`) through the five-function C11 ABI in
`chroma_native_c_abi.h`.

- **Default builds (`ENABLE_CHROMA=0`):** No Chroma header or library is linked.
  Importing `(library chroma)` reports `(ChromaInfoV1 False "disabled" "chroma-c-abi-v1")`
  and refuses `open`/`request`/`close` cleanly with `chroma:unavailable`.
- **Optional enabled builds (`ENABLE_CHROMA=1`):** Supply `CHROMA_LIB_DIR` (or
  `CHROMA_LIBS`) pointing to a `libchroma_native_c_abi` artifact built from the
  locked upstream source specified in `LOCK.json` using `rustc 1.92.0` and
  `clang-21` with statically linked LLVM `libc++`/`libc++abi` (matching upstream
  wheel HNSW `std::priority_queue` tie-breaking with zero `libpython` and zero
  `libstdc++`).
- **Transport and ownership:** Calls execute synchronously in-process with no
  TCP/HTTP listener. Live handles live in CeTTa's native owner registry
  (`chroma-store`), share state across aliases, close deterministically on
  `chroma:close` (synchronously draining the SQLite pool and runtime), and
  release automatically on handle cleanup.

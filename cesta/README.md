# Cesta

Cesta adds opt-in ownership checking, checked spans, and typed macros to C11 and GNU C. Write `.cesta` files or opt plain `.c` files into checking via adjacent `.c.ownership` contracts, keep C's data layout and calling conventions, and compile with GCC or Clang. Cesta can export the generated C so you can build it directly with your C toolchain.

Cesta also provides tools to inspect existing C, including name binding, types, and preprocessor macro dependencies. See the [design manifesto](MANIFESTO.md).

## Quick Start

### Requirements

- A POSIX environment with GNU Make and a C11 compiler such as GCC or Clang

### Build

From CeTTa's root, run `make cesta` to build `cesta/build/cesta`.
To package the committed source, run
`git archive --prefix=cesta/ -o cesta.tar HEAD:cesta` from the same directory.
The archive includes the examples, public headers, packages and tests.

The following commands run from the Cesta directory, either inside CeTTa
or on its own.

```sh
make
```

This builds `./build/cesta` with the grammars and presentations embedded.
A host C compiler builds the grammar reader first. That reader generates
grammars from the C dialect definitions for the complete compiler. Neither stage
needs CeTTa, Python or a proof assistant. `make -s compiler-inputs` lists the
files needed to reproduce this build.

Edit Cesta here. CeTTa builds its host tool from these same inputs and
uses the parser directly in its GSLT reader. The compiler cache includes
the host compiler and build recipe. Changing a test leaves the cache intact.

### Try It

**1. Ownership-checked native C (`native-c/1`)**

[`OwnedBuffer.cesta`](ownership/examples/OwnedBuffer.cesta) declares an owning buffer and a borrowed read view over ordinary C structs. Cesta checks the move, the read borrow, and the final `free` before compiling.

```sh
./build/cesta cc --cc cc -std=c11 ownership/examples/OwnedBuffer.cesta -o build/owned_buffer
./build/owned_buffer

# Inspect the generated plain C.
./build/cesta export-c ownership/examples/OwnedBuffer.cesta -- -std=c11
```

**2. Checked scalar spans (`checked-c/1`) and borrow rejection**

```sh
# Check permissions and types, then print the generated C.
./build/cesta checked check checked/examples/CopySpan.cesta
./build/cesta export-c checked/examples/CopySpan.cesta --

# This example is expected to fail because its write borrows overlap.
./build/cesta checked check checked/examples/RefusedAliasing.cesta
```

The second write borrow produces this diagnostic.

```text
checked/examples/RefusedAliasing.cesta:11:7: error: access conflicts with a live write borrow
   11 |       (borrow second write bytes)
      |       ^
```

**3. Typed, evaluate-once macros**

[`examples/macros/square.cesta`](examples/macros/square.cesta) uses a module-declared `square-once` macro. It prints `4 3` because `(square-once (post++ n))` squares the original value and increments `n` once.

```sh
./build/cesta cc --cc cc -std=gnu11 examples/macros/square.cesta -o build/square
./build/square
# 4 3
```

**4. Native headers and preprocessor interop**

```sh
./build/cesta cc --cc cc -std=c11 -Iexamples/native examples/native/hello.cesta -o build/hello
./build/hello
# ordinary C headers: 8
```

**5. Inspecting existing plain C**

```sh
printf 'int add(int a, int b) { return a + b; }\n' > build/add.c
./build/cesta view --as compact-c/2 build/add.c
./build/cesta types --std=c11 build/add.c
```

## What Cesta Provides

| Area | What it does | Reference |
|---|---|---|
| **Ownership over native C (`native-c/1` & `.c.ownership`)** | Static checks for borrows, disjoint struct fields, nullable pointers, bounded views, owning buffers, opaque capabilities, borrowed returns, and callbacks—inline in `.cesta` or beside plain `.c` files via `(cesta ownership-unit/1 ...)`. `export-interface`, `link-check`, `check`, and `audit` compose and account for trust boundaries across translation units with human or `--json` diagnostics. Ownership profiles cover x86-64 SysV and AArch64 AAPCS64 LP64. | [ownership/INTERFACE.txt](ownership/INTERFACE.txt) |
| **Checked scalar spans (`checked-c/1`)** | Sequential typed-span fragment with static permissions (`read`, `write`, `own`), explicit effects, observable bounds/arithmetic checks, module imports, and optional compiler hint attributes (`-DCESTA_CHECKED_OPTIMIZE=1`). | [checked/INTERFACE.txt](checked/INTERFACE.txt) |
| **C11 / GNU C front end & semantics** | Rule-by-rule C11 + GNU C grammar, preprocessor provenance and macro-read auditing (`pp`), name binding (`bind`), C11 typing and implicit conversions (`types`), struct-field reference queries (`bind --fields`), enum-use auditing (`enum-use`), and typed record visitors (`record-visitor`). | [semantics/INTERFACE.txt](semantics/INTERFACE.txt), [records/INTERFACE.txt](records/INTERFACE.txt) |
| **Compact authoring & views** | Structured presentations (`compact-c/2`, `cmera-style/1`), preprocessor forms in `native-c/1` units, and a separate lossless source format. Source mappings point compiler diagnostics at the authored file. | [authoring/INTERFACE.txt](authoring/INTERFACE.txt), [presentations/INTERFACE.txt](presentations/INTERFACE.txt) |
| **Typed macros & record families** | Module-declared hygienic macros with typed arguments and explicit evaluation rules, plus libraries for checked narrowing, worklists, sizes, probes, and parameterized record families. | [macros/INTERFACE.txt](macros/INTERFACE.txt) |
| **Single-source declarations** | Generate C headers and machine-readable records from declared machine-word layouts, typed tables, operation contracts, and executable resource protocols. | [layouts/INTERFACE.txt](layouts/INTERFACE.txt), [tables/INTERFACE.txt](tables/INTERFACE.txt), [operations/INTERFACE.txt](operations/INTERFACE.txt), [protocols/INTERFACE.txt](protocols/INTERFACE.txt) |
| **Optional adapters** | `jit-check` checks whether a translation unit meets a JIT target's admission rules. Separate adapters provide in-process MIR and LLVM ORC JIT, HOL Light checks of selected x86 artifacts, and ASan arena hooks. | [MIR](adapters/mir/INTERFACE.txt), [LLVM ORC](adapters/llvm-orc/INTERFACE.txt), [HOL Light](adapters/hol/INTERFACE.txt), [t-ISA](adapters/tisa/INTERFACE.txt), [ASan](adapters/asan/INTERFACE.txt) |

## Project & Makefile Integration

### Project builds (`cesta.project`)

For a project with an `app.cesta` source file, save this as `cesta.project` in the same directory.

```lisp
(cesta project/1
  (compiler cc)
  (out "out")
  (profile hosted (flags "-std=c11" "-O2" "-Wall" "-Werror"))
  (target app (profile hosted) (sources "app.cesta") (include ".")))
```

With `cesta` on your `PATH`, run these commands from the project directory.

```sh
cesta check --json app          # Fast syntax, ownership and link-contract check without linking
cesta audit app                 # Trust ledger: checked, unchecked, foreign and unannotated code
cesta lock                      # Pin declared (package ...) source, interface, ABI and receipt hashes
cesta build app
cesta build --export-c exported app
make -C exported
```

The export writes plain C and a `GNUmakefile` to `exported/`. See [`packages/posix/`](packages/posix/cesta_posix.h.ownership) and [`packages/zlib/`](packages/zlib/cesta_zlib.h.ownership) for checked C library wraps using opaque capabilities and bounded byte views.

### Dropping into an existing `Makefile`

Include [`cesta.mk`](cesta.mk) to compile `.cesta` and `.csexp` sources alongside ordinary `.c` files. Set `CESTA` to the path to your built executable if needed.

```makefile
CESTA ?= ./build/cesta
include cesta.mk
```

## CLI Summary

Run `./build/cesta` with no arguments for command usage.

| Task | Commands |
|---|---|
| Check, audit and lock | `cesta check`, `cesta audit`, `cesta lock`, `cesta link-check`, `cesta checked`, `cesta jit-check` |
| Build and export | `cesta cc`, `cesta build`, `cesta expand`, `cesta export-c`, `cesta export-header`, `cesta export-interface` |
| Analyze C | `cesta pp`, `cesta read`, `cesta write`, `cesta bind`, `cesta types`, `cesta census`, `cesta enum-use`, `cesta record-visitor` |
| Work with presentations and grammars | `cesta view`, `cesta convert`, `cesta check-grammar`, `cesta check-module`, `cesta module-grammar` |
| Generate declarations and check macros | `cesta layout`, `cesta tables`, `cesta operations`, `cesta protocol`, `cesta check-macros` |

## Testing & Qualification

When a CeTTa executable is available, the MeTTa suites build and run C and
Cesta programs with GCC and Clang. Pass `CETTA=/path/to/cetta` to select
an installed host. The default is `../cetta`.

```sh
make check-metta            # Native examples, diagnostics, contracts and refusals
make check-metta-full       # Extended compiler, ownership and protocol suites
make check-metta-bootstrap  # Rebuild from compiler inputs with GCC and Clang
make check-metta METTA_TESTS="project_check project_audit project_lock"
```

The bootstrap test starts with the listed compiler inputs, builds Cesta
directly with each host compiler, then rebuilds through the first Cesta
driver and compares the binaries. GCC or Clang performs code generation
in both passes. The project generator test exercises the reverse direction
by running an authored MeTTa generator from Cesta.

The original regression suite uses Python 3, GCC and Clang. It also
covers the independent C11 grammar inventory, the qualification and
admission caches, and the optional Lean package comparison. Both `make check`
and `make test` read the MeTTaIL GSLT reference grammar and fixtures. Set
`REFERENCE_SYNTAX` and `REFERENCE_FIXTURES` to select those files. Optional
qualification runs use `CESTA_WORKSPACE` for external projects and
`CESTA_CETTA_CORPUS` to select a separate CeTTa source corpus.
The source round trip in this tree covers CeTTa's `src/`, `native/` and
`cesta/src/` directories. An external corpus retains its own `src/` and
`runtime/` layout.

```sh
make test-user-standalone  # Standalone builds and plain-C export
make check                 # Smoke tests
make test                  # Regression suite
```

`make qualify` adds sanitizer builds, external C corpora, and Lean checks. MIR, LLVM ORC, and HOL Light have separate qualification targets with requirements in their adapter docs.

## Repository Layout

```text
src/            Cesta compiler, C11/GNU parser, semantic/type checker, ownership checker, generators
grammar/        C11, GNU C, and preprocessing grammar modules and profiles
presentations/  Compact S-expression presentation definitions (compact-c/2, cmera-style/1)
ownership/      Native C ownership documentation and examples
packages/       Checked library interface wraps (POSIX subset, zlib stream API), contracts for Lean's C interface
checked/        checked-c/1 scalar-span documentation and examples
macros/         Structured typed macro modules (Narrowing, Worklists, Records, Sizes, Probes)
layouts/        Machine-word layout declarations
protocols/      Executable resource/control protocols
operations/     Operation contract specs
tables/         Declared table tooling docs
records/        Typed record visitor docs
examples/       Runnable native, compact, macro, and narrowing examples
tests/          MeTTa suites, fixtures, original regression tests and development.mk
adapters/       Optional MIR JIT, LLVM ORC JIT, HOL Light, t-ISA, ASan, and CeTTa adapters
tools/          Build helpers (grammar/presentation embedding)
cesta.mk        Drop-in GNU Make rules for .cesta and .csexp files
MANIFESTO.md    Design principles and long-term direction
```

## Scope of the checks

Native ownership checks apply to annotated code and rely on the obligations declared for foreign or unchecked calls. The checker rejects unsupported constructs. Ownership annotations are erased during lowering. A `checked-c/1` export includes the fragment's runtime bounds and arithmetic checks, including their failure behavior.

## License

MIT — see [LICENSE](LICENSE).

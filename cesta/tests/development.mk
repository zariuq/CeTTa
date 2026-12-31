# External fixtures and optional adapters are separate from the compiler.
CESTA_WORKSPACE ?= $(if $(wildcard ../native/gslt/build.mk),../../..,..)
export CESTA_WORKSPACE := $(abspath $(CESTA_WORKSPACE))
REFERENCE_SYNTAX ?= $(CESTA_WORKSPACE)/hyperon/MeTTaIL/GSLT/src/main/bnfc/metta_venus.cf
REFERENCE_FIXTURES ?= $(CESTA_WORKSPACE)/hyperon/MeTTaIL/GSLT/src/test/module
CETTA_SOURCE ?= ../src
C11PARSER_TESTS ?= $(CESTA_WORKSPACE)/repos/C11parser/tests

# CeTTa runs these tests after bootstrap. This stage is optional for
# users who only need the standalone compiler.
CETTA ?= ../cetta
METTA_FRONTEND = test_tiers driver literal_bytes unicode_names read_warnings gnu_extensions \
	source_trees source_driver pp_core pp_macro_reads provenance_controls field_references \
	examples compact_examples native_authoring build_dependencies formatting gnu_inventory \
	semantic_controls conversion_boundaries aarch64_abi c_printer presentation_driver \
	presentation_semantics half_floats one_language compiler_builds region_debug
METTA_MACROS = macro_prescan macro_engine macro_definition_ports macro_native_names \
	macro_types macro_narrowing macro_sizes macro_worklists macro_probes \
	macro_records macro_export macro_program_export
METTA_OWNERSHIP = ownership_core ownership_arrays ownership_switch ownership_switch_exhaustive \
	ownership_nullable_loops ownership_control_flow ownership_runtime ownership_unchecked \
	ownership_views ownership_whole_views ownership_buffers ownership_frame ownership_record_results \
	ownership_record_values ownership_callbacks ownership_callback_interfaces ownership_interfaces \
	ownership_link ownership_refinement ownership_abi ownership_counted ownership_retained ownership_scoped
METTA_PROTOCOLS = protocols protocol_loops protocol_call_once protocol_certificates protocol_bound_resources
METTA_TABLES = tables table_accessors enum_use region_admission export_counters layouts layout_edges record_visitors
METTA_CHECKED = checked_core checked_libraries checked_spans checked_contracts checked_hints \
	checked_imports checked_flat_spans checked_foreign_abi checked_operations jit_check
METTA_PROJECTS = json_diagnostics project_check project_audit project_lock plain_c_sidecar \
	user_standalone package_wraps project_build project_generators
METTA_REGRESSION = $(METTA_FRONTEND) $(METTA_MACROS) $(METTA_OWNERSHIP) $(METTA_PROTOCOLS) \
	$(METTA_TABLES) $(METTA_CHECKED) $(METTA_PROJECTS)
METTA_SMOKE = test_tiers source_trees pp_core source_driver driver literal_bytes unicode_names \
	macro_prescan macro_definition_ports macro_export macro_program_export export_counters \
	tables table_accessors enum_use layouts layout_edges protocols protocol_loops region_admission \
	ownership_core ownership_counted ownership_retained ownership_scoped checked_core checked_libraries checked_spans checked_contracts \
	json_diagnostics project_check project_audit project_lock plain_c_sidecar formatting user_standalone
.PHONY: check-metta check-metta-full check-metta-bootstrap
check-metta: METTA_TESTS ?= $(METTA_SMOKE)
check-metta-full: METTA_TESTS ?= $(METTA_REGRESSION)
check-metta-full: $(if $(filter gnu_inventory,$(or $(METTA_TESTS),$(METTA_REGRESSION))),build/syntax-probe)
check-metta: $(if $(filter gnu_inventory,$(METTA_TESTS)),build/syntax-probe)
check-metta-bootstrap: METTA_TESTS := workbench
check-metta check-metta-full check-metta-bootstrap: build/cesta
	@set -eu; unset MAKEFLAGS MFLAGS MAKELEVEL MAKEOVERRIDES MAKEFILES; \
	export CESTA_TEST_HOST="$(CETTA)"; \
	test -n "$(strip $(METTA_TESTS))"; \
	for suite in $(METTA_TESTS); do \
		set -- "$(CURDIR)/build/cesta"; \
		case "$$suite" in \
			gnu_inventory) set -- "$$@" --self-test;; \
			source_trees) set -- "$$@" --core-only;; \
			ownership_arrays) set -- "$$@" --runtime;; \
		esac; \
		case "$$suite" in \
			ownership_arrays|ownership_core|ownership_counted|ownership_runtime|protocol_loops) \
				if test "$@" = check-metta; then set -- "$$@" --quick; fi;; \
		esac; \
		echo "Cesta $$suite"; \
		result=$$("$(CETTA)" --quiet --no-results --lang petta "tests/$$suite.metta" "$$@") || \
			{ printf '%s\n' "$$result" >&2; exit 1; }; \
		case "$$result" in 'PASS '*) printf '%s\n' "$$result";; \
			*) printf '%s\n' "No pass from $$suite" "$$result" >&2; exit 1;; esac; \
	done

.PHONY: test test-reference test-c test-examples test-driver test-literal-bytes

.PHONY: test-formatting
test-formatting:
	python3 -B tests/formatting.py

.PHONY: test-field-references
test-field-references: build/cesta
	python3 -B tests/field_references.py

.PHONY: test-user-standalone
test-user-standalone: build/cesta
	python3 -B tests/user_standalone.py

.PHONY: test-region-debug
test-region-debug:
	python3 -B tests/region_debug.py

.PHONY: test-record-visitors
test-record-visitors: build/cesta
	python3 -B tests/record_visitors.py

.PHONY: qualify-cetta-record-visitors
qualify-cetta-record-visitors: build/cesta
	python3 -B adapters/cetta/run.py $(CETTA_RECORD_FLAGS)

.PHONY: qualify-bundled-bootstrap
qualify-bundled-bootstrap:
	python3 -B tests/user_standalone.py --bootstrap-only

# Independent artifact qualification; no HOL dependency in ordinary tiers.
.PHONY: qualify-hol-copy
qualify-hol-copy: build/cesta
	python3 -B adapters/hol/pilot/run.py --s2n "$(or $(S2N),$(CESTA_WORKSPACE)/repos/s2n-bignum)" --hol "$(or $(HOLDIR),$(CESTA_WORKSPACE)/repos/hol-light)" $(HOL_COPY_FLAGS)

.PHONY: qualify-mixed-leaves qualify-hol-mixed-leaves
qualify-mixed-leaves: build/cesta
	python3 -B adapters/tisa/run.py $(TISA_ADAPTER_PATHS) $(MIXED_LEAF_FLAGS)

qualify-hol-mixed-leaves: build/cesta
	python3 -B adapters/tisa/run.py $(TISA_ADAPTER_PATHS) --prove $(MIXED_LEAF_FLAGS)

# This optional adapter targets the experimental P0 ABI. The in-tree
# higher-order Transform engine uses a different calling convention.
TISA_RUNTIME ?= $(CESTA_WORKSPACE)/tcalc
TISA_ADAPTER_PATHS = --tcalc "$(abspath $(TISA_RUNTIME))" --s2n "$(CESTA_WORKSPACE)/repos/s2n-bignum" --hol "$(CESTA_WORKSPACE)/repos/hol-light"
build/cesta-tisa: adapters/tisa/cesta_tisa.c src/base.c src/atom.c src/digest.c src/cesta.h src/digest.h $(TISA_RUNTIME)/tisa/tisa.h $(TISA_RUNTIME)/tisa/tisa_core.c $(TISA_RUNTIME)/tisa/tisa_emit_x86.c $(TISA_RUNTIME)/tisa/tisa_specialize.c
	mkdir -p build
	$(CC) $(CPPFLAGS) $(CFLAGS) -std=c11 -Wall -Wextra -Werror -ffunction-sections -fdata-sections -Wl,--gc-sections -Isrc -I$(TISA_RUNTIME) adapters/tisa/cesta_tisa.c src/base.c src/atom.c src/digest.c $(TISA_RUNTIME)/tisa/tisa_core.c $(TISA_RUNTIME)/tisa/tisa_emit_x86.c $(TISA_RUNTIME)/tisa/tisa_specialize.c -o $@

# Optional in-process MIR JIT adapter; ordinary builds do not depend on MIR.
MIR_DIR ?= $(CESTA_WORKSPACE)/repos/mir
build/cesta-mir: adapters/mir/cesta_mir.c adapters/mir/cesta_mir_spawn.c adapters/mir/cesta_mir.h src/jit_params.c src/jit_params.h src/base.c src/atom.c src/digest.c src/cesta.h src/digest.h $(MIR_DIR)/mir.h $(MIR_DIR)/mir-gen.h $(MIR_DIR)/c2mir/c2mir.h $(MIR_DIR)/libmir.a
	mkdir -p build
	$(CC) $(CPPFLAGS) $(CFLAGS) -std=c11 -Wall -Wextra -Werror -Isrc -I$(MIR_DIR) -I$(MIR_DIR)/c2mir adapters/mir/cesta_mir.c adapters/mir/cesta_mir_spawn.c src/jit_params.c src/base.c src/atom.c src/digest.c $(MIR_DIR)/libmir.a -lm -ldl -lpthread -o $@

.PHONY: qualify-mir-jit qualify-mir-cetta-regions
qualify-mir-jit: build/cesta build/cesta-mir
	python3 -B adapters/mir/run.py --mir "$(abspath $(MIR_DIR))" $(MIR_JIT_FLAGS)

qualify-mir-cetta-regions: build/cesta build/cesta-mir
	python3 -B adapters/mir/qualify_cetta_regions.py --mir "$(abspath $(MIR_DIR))" $(MIR_CETTA_FLAGS)

# Optional in-process LLVM ORC LLJIT adapter; ordinary builds do not depend on LLVM.
LLVM_CONFIG ?= llvm-config-21
build/cesta-llvm-orc: adapters/llvm-orc/cesta_llvm_orc.c adapters/llvm-orc/cesta_llvm_orc.h src/base.c src/atom.c src/digest.c src/cesta.h src/digest.h
	mkdir -p build
	$(CC) $(CPPFLAGS) $(CFLAGS) -std=c11 -Wall -Wextra -Werror -Isrc -I$$($(LLVM_CONFIG) --includedir) adapters/llvm-orc/cesta_llvm_orc.c src/base.c src/atom.c src/digest.c $$($(LLVM_CONFIG) --ldflags --libs core orcjit native bitreader) -lpthread -o $@

.PHONY: qualify-llvm-orc-jit
qualify-llvm-orc-jit: build/cesta build/cesta-llvm-orc
	python3 -B adapters/llvm-orc/run.py $(LLVM_ORC_JIT_FLAGS)

build/test-foundation build/test-modules build/test-c-scope build/test-grammar-trees build/syntax-probe build/test-presentations build/test-presentation-coverage build/test-whole-program-trees: src/sema.h

build/test-foundation: tests/foundation.c $(LIBSOURCES) src/cesta.h
	mkdir -p build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) tests/foundation.c $(LIBSOURCES) -o $@

build/test-modules: tests/modules.c $(LIBSOURCES) src/cesta.h
	mkdir -p build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) tests/modules.c $(LIBSOURCES) -o $@

test-reference: build/test-modules
	./build/test-modules $(REFERENCE_SYNTAX) $(REFERENCE_FIXTURES)

.PHONY: test-modules test-workbench
test-modules: build/test-modules grammar/TheoryModule.cf
	./build/test-modules grammar/TheoryModule.cf

test-workbench: build/cesta
	python3 tests/workbench.py

build/test-c-scope: tests/c_scope.c $(LIBSOURCES) src/cesta.h
	mkdir -p build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) tests/c_scope.c $(LIBSOURCES) -o $@

test-c: build/C11.cf build/test-c-scope

test-c: build/CGNU.cf
	./build/test-c-scope build/C11.cf grammar/C11.profile
	./build/test-c-scope build/CGNU.cf grammar/CGNU.profile

test-examples: build/cesta build/C11.cf build/CGNU.cf
	python3 tests/examples.py

test-driver: build/cesta
	python3 tests/driver.py

.PHONY: test-native-authoring
test-native-authoring: build/cesta
	python3 -B tests/native_authoring.py

.PHONY: test-one-language
test-one-language: build/cesta
	python3 -B tests/one_language.py

.PHONY: test-project-build
test-project-build: build/cesta
	python3 -B tests/project_build.py
	python3 -B tests/project_generators.py
	python3 -B tests/read_warnings.py

.PHONY: test-macro-engine
test-macro-engine: build/cesta
	python3 -B tests/macro_engine.py

.PHONY: test-macro-native-names
test-macro-native-names: build/cesta
	python3 -B tests/macro_native_names.py

.PHONY: test-macro-definition-ports
test-macro-definition-ports: build/cesta
	python3 -B tests/macro_definition_ports.py

.PHONY: test-macro-port-admission
test-macro-port-admission: build/cesta
	python3 -B tests/macro_port_admission.py

.PHONY: test-macro-types test-macro-narrowing
test-macro-types: build/cesta
	python3 -B tests/macro_types.py

test-macro-narrowing: build/cesta
	python3 -B tests/macro_narrowing.py

.PHONY: test-macro-worklists
test-macro-worklists: build/cesta
	python3 -B tests/macro_worklists.py

.PHONY: test-macro-records test-macro-records-admission
test-macro-records: build/cesta
	python3 -B tests/macro_records.py

test-macro-records-admission: build/cesta test-ownership-model
	python3 -B tests/macro_records.py --admit

.PHONY: test-macro-sizes test-macro-probes
test-macro-sizes: build/cesta
	python3 -B tests/macro_sizes.py

test-macro-probes: build/cesta
	python3 -B tests/macro_probes.py

.PHONY: test-macro-prescan
test-macro-prescan: build/cesta
	python3 -B tests/macro_prescan.py

.PHONY: test-macro-admission
test-macro-admission: build/cesta
	python3 -B tests/macro_admission.py

test-literal-bytes: build/cesta
	python3 tests/literal_bytes.py

.PHONY: test-c-printer
test-c-printer: build/cesta
	python3 -B tests/c_printer.py

build/test-grammar-trees: tests/grammar_trees.c $(LIBSOURCES) src/cesta.h
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) tests/grammar_trees.c $(LIBSOURCES) -o $@

.PHONY: test-grammar-trees
test-grammar-trees: build/test-grammar-trees build/C11.cf build/CGNU.cf
	./build/test-grammar-trees build/C11.cf grammar/C11.profile 10000
	./build/test-grammar-trees build/CGNU.cf grammar/CGNU.profile 10000

.PHONY: test-coverage
test-coverage:
	python3 -B tests/n1570_coverage.py --self-test --report build/audit-coverage/normative_coverage_report.json

.PHONY: test-metadata test-petta
test-metadata: build/cesta build/C11.cf build/CGNU.cf
	python3 -B tests/metadata_admission.py $(METADATA_TEST_FLAGS)

test-petta: build/cesta
	python3 -B tests/petta_analysis.py $(PETTA_TEST_FLAGS)

build/syntax-probe: tests/syntax_probe.c $(LIBSOURCES) src/cesta.h
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) tests/syntax_probe.c $(LIBSOURCES) -o $@

.PHONY: test-mutants
test-mutants: build/syntax-probe build/CGNU.cf
	python3 tests/syntax_mutants.py

# Only the external corpus checks use CeTTa's standalone data reader.
CETTA_READER_MK := $(CETTA_SOURCE)/../mk/standalone_reader.mk
ifneq ($(wildcard $(CETTA_READER_MK)),)
include $(CETTA_READER_MK)
endif
CETTA_READER_SOURCES := $(addprefix $(CETTA_SOURCE)/,$(CETTA_READER_FILES))
build/cetta-data-reader: tests/cetta_data_reader.c $(CETTA_READER_MK) $(CETTA_READER_SOURCES) $(wildcard $(CETTA_SOURCE)/*.h $(CETTA_SOURCE)/binding/*.h)
	mkdir -p build
	$(CC) -std=c11 -O2 -g0 -pthread -ffunction-sections -fdata-sections -I$(CETTA_SOURCE) $< $(CETTA_READER_SOURCES) -Wl,--gc-sections -lm -o $@

.PHONY: test-corpora test-c11parser
test-corpora: build/cesta build/cetta-data-reader build/syntax-probe
	python3 -B tests/corpus_suite.py

test-c11parser: build/cesta
	python3 -B tests/c11parser_oracle.py $(C11PARSER_TESTS)

.PHONY: test-lean
test-lean:
	python3 -B tests/lean_contracts.py $(LEAN_TEST_FLAGS)

build/test-presentations: tests/presentations.c $(LIBSOURCES) src/cesta.h
	mkdir -p build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) tests/presentations.c $(LIBSOURCES) -o $@

.PHONY: test-presentations
test-presentations: build/test-presentations build/CGNU.cf
	./build/test-presentations

.PHONY: test-presentation-driver
test-presentation-driver: build/cesta
	python3 -B tests/presentation_driver.py

build/test-wire: tests/wire.c src/base.c src/atom.c src/wire.c src/cesta.h
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) tests/wire.c src/base.c src/atom.c src/wire.c -o $@

.PHONY: test-wire
test-wire: build/test-wire
	./build/test-wire

.PHONY: test-portable-readers
test-portable-readers: build/cesta build/test-wire build/cetta-data-reader
	python3 -B tests/portable_readers.py $(PORTABLE_READER_TEST_FLAGS)

.PHONY: test-presentation-admission
test-presentation-admission: test-presentations test-presentation-coverage test-lean
	python3 -B tests/presentation_admission.py $(PRESENTATION_TEST_FLAGS)
	python3 -B tests/presentation_admission.py --input-prefix presentation-complete --output build/presentation-complete-admission $(COMPLETE_PRESENTATION_TEST_FLAGS)
	python3 -B tests/presentation_admission.py --input-prefix presentation-cmera-complete --output build/presentation-cmera-complete-admission $(COMPLETE_PRESENTATION_TEST_FLAGS)
	python3 -B tests/presentation_admission.py --input-prefix presentation-cmera-controls --output build/presentation-cmera-controls-admission $(COMPLETE_PRESENTATION_TEST_FLAGS)
	python3 -B tests/presentation_admission.py --input-prefix presentation-compact2-complete --output build/presentation-compact2-complete-admission $(COMPLETE_PRESENTATION_TEST_FLAGS)
	python3 -B tests/presentation_admission.py --input-prefix presentation-compact2-controls --output build/presentation-compact2-controls-admission $(COMPLETE_PRESENTATION_TEST_FLAGS)

build/test-presentation-coverage: tests/presentation_coverage.c $(LIBSOURCES) src/cesta.h
	mkdir -p build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) tests/presentation_coverage.c $(LIBSOURCES) -o $@

.PHONY: test-presentation-coverage
test-presentation-coverage: build/test-presentation-coverage build/CGNU.cf
	./build/test-presentation-coverage
	./build/test-presentation-coverage presentation-cmera-complete cmera-style/1
	./build/test-presentation-coverage presentation-compact2-complete compact-c/2

build/test-whole-program-trees: tests/whole_program_trees.c $(LIBSOURCES) src/cesta.h
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) tests/whole_program_trees.c $(LIBSOURCES) -o $@

.PHONY: test-whole-program-trees
test-whole-program-trees: build/test-whole-program-trees build/CGNU.cf
	./build/test-whole-program-trees 10000

.PHONY: test-build-dependencies
test-build-dependencies: build/cesta
	python3 -B tests/build_dependencies.py

.PHONY: test-compact-examples
test-compact-examples: build/cesta
	python3 -B tests/compact_examples.py

.PHONY: test-presentation-corpora
test-presentation-corpora: build/cesta build/cetta-data-reader
	python3 -B tests/presentation_qualification.py --reuse $(PRESENTATION_CORPUS_TEST_FLAGS)

.PHONY: test-presentation-semantics
test-presentation-semantics: build/cesta
	python3 -B tests/presentation_semantics.py

.PHONY: test-semantics test-semantic-corpora test-type-admission
test-semantics: build/cesta
	python3 -B tests/semantic_controls.py
	python3 -B tests/conversion_boundaries.py
	python3 -B tests/aarch64_abi.py

test-semantic-corpora: build/cesta
	python3 -B tests/semantic_corpus.py $(SEMANTIC_CORPUS_TEST_FLAGS)

test-type-admission: test-semantic-corpora test-lean
	python3 -B tests/type_admission.py $(TYPE_ADMISSION_TEST_FLAGS)

.PHONY: check test-qualification-controls test-foundation
test-foundation: build/test-foundation
	./build/test-foundation

test-qualification-controls:
	python3 -B tests/qualification_controls.py

.PHONY: test-source test-source-core test-pp-core test-pp-corpora
test-source: build/cesta
	python3 -B tests/source_trees.py

test-source-core: build/cesta
	python3 -B tests/source_trees.py --core-only

test-pp-core: build/cesta
	python3 -B tests/pp_core.py

test-pp-corpora: build/cesta
	python3 -B tests/preprocessor_corpus.py $(PP_CORPUS_TEST_FLAGS)

.PHONY: test-compiler-builds test-provenance-corpora test-provenance-core
test-compiler-builds: build/cesta
	python3 -B tests/compiler_builds.py

test-provenance-corpora: build/cesta
	python3 -B tests/provenance_corpus.py $(PROVENANCE_CORPUS_TEST_FLAGS)

test-provenance-core: build/cesta
	python3 -B tests/provenance_controls.py

.PHONY: test-gnu-extensions test-half-floats
test-half-floats: build/cesta
	python3 -B tests/half_floats.py

test-gnu-extensions: build/cesta
	python3 -B tests/gnu_extensions.py

.PHONY: test-unicode-names
test-unicode-names: build/cesta
	python3 -B tests/unicode_names.py

.PHONY: test-source-driver
test-source-driver: build/cesta
	python3 -B tests/source_driver.py

.PHONY: test-schema-extension-admission
test-schema-extension-admission: build/cesta test-lean
	python3 -B tests/schema_extension_admission.py $(SCHEMA_EXTENSION_TEST_FLAGS)

build/conflict-certificate: tests/conflict_certificate.c $(LIBSOURCES) src/cesta.h src/sema.h
	mkdir -p build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) tests/conflict_certificate.c $(LIBSOURCES) -o $@

.PHONY: test-conflict-admission
test-conflict-admission: build/conflict-certificate build/C11.cf build/CGNU.cf
	python3 -B tests/conflict_admission.py $(CONFLICT_TEST_FLAGS)

.PHONY: test-macro-export test-macro-program-export test-export-counters test-export-counters-cetta test-tiers
test-macro-program-export: build/cesta
	python3 -B tests/macro_program_export.py

test-macro-export: build/cesta
	python3 -B tests/macro_export.py

test-export-counters: build/cesta
	python3 -B tests/export_counters.py $(EXPORT_COUNTER_TEST_FLAGS)

test-export-counters-cetta: build/cesta
	python3 -B tests/export_counters.py --cetta $(CETTA_SOURCE) $(EXPORT_COUNTER_TEST_FLAGS)

.PHONY: test-export-admission
test-export-admission: build/cesta
	python3 -B tests/export_admission.py $(EXPORT_ADMISSION_TEST_FLAGS)

.PHONY: test-layouts test-layout-admission test-layout-cetta test-layout-edges test-layout-sanitizers test-layout-bridge test-layout-model
test-layouts: build/cesta
	python3 -B tests/layouts.py

test-layout-edges: build/cesta
	python3 -B tests/layout_edges.py

test-layout-sanitizers: build/cesta
	python3 -B tests/layout_edges.py --sanitize

test-layout-model: build/cesta
	python3 -B tests/lean_contracts.py --layouts-only $(LEAN_TEST_FLAGS)

test-layout-bridge: test-layout-model
	python3 -B tests/lean_contracts.py --layouts-only --layout-bridge $(LEAN_TEST_FLAGS)

test-layout-admission: build/cesta test-layout-model
	python3 -B tests/layout_admission.py $(LAYOUT_ADMISSION_TEST_FLAGS)

test-layout-cetta: build/cesta
	python3 -B tests/layout_cetta.py $(LAYOUT_CETTA_TEST_FLAGS)

.PHONY: test-operation-audit
test-operation-audit:
	python3 -B tests/operation_audit.py $(OPERATION_AUDIT_TEST_FLAGS)

.PHONY: test-operation-model test-operations
test-operation-model: build/cesta
	python3 -B tests/lean_contracts.py --operations-only $(LEAN_TEST_FLAGS)

test-operations: build/cesta test-operation-model test-table-model
	python3 -B tests/operations.py $(OPERATIONS_TEST_FLAGS)

.PHONY: test-operation-proposal
test-operation-proposal: build/cesta test-operation-model
	python3 -B tests/operation_proposal.py $(OPERATION_PROPOSAL_TEST_FLAGS)

.PHONY: test-tables test-table-model test-table-admission test-operation-protocol
test-tables: build/cesta
	python3 -B tests/tables.py

test-table-model: build/cesta
	python3 -B tests/lean_contracts.py --tables-only $(LEAN_TEST_FLAGS)

test-table-admission: build/cesta test-table-model
	python3 -B tests/table_admission.py $(TABLE_ADMISSION_TEST_FLAGS)

test-operation-protocol: build/cesta test-operation-model
	python3 -B tests/operation_protocol.py $(OPERATION_PROTOCOL_TEST_FLAGS)

.PHONY: test-protocols test-protocol-model test-protocol-admission test-protocol-loops test-protocol-loop-admission test-protocol-certificates test-protocol-call-once test-protocol-bound-resources
test-protocols: build/cesta
	python3 -B tests/protocols.py

test-protocol-loops: build/cesta
	python3 -B tests/protocol_loops.py

test-protocol-certificates: build/cesta
	python3 -B tests/protocol_certificates.py

test-protocol-call-once: build/cesta
	python3 -B tests/protocol_call_once.py

test-protocol-bound-resources: build/cesta test-protocol-model
	python3 -B tests/protocol_bound_resources.py

test-protocol-loop-admission: build/cesta test-protocol-model
	python3 -B tests/protocol_loop_admission.py $(PROTOCOL_ADMISSION_TEST_FLAGS)

test-protocol-model: build/cesta
	python3 -B tests/lean_contracts.py --protocols-only $(LEAN_TEST_FLAGS)

test-protocol-admission: build/cesta test-protocol-model
	python3 -B tests/protocol_admission.py $(PROTOCOL_ADMISSION_TEST_FLAGS)

.PHONY: test-checked-core test-checked-libraries test-checked-imports test-checked-model test-checked-admission test-checked-sanitizers test-checked-generated test-checked-hints
test-checked-core: build/cesta
	python3 -B tests/checked_core.py

.PHONY: test-checked-spans test-checked-spans-admission test-checked-flat-spans
test-checked-spans: build/cesta
	python3 -B tests/checked_spans.py

test-checked-spans-admission: build/cesta test-checked-model
	python3 -B tests/checked_spans_admission.py $(CHECKED_SPANS_ADMISSION_TEST_FLAGS)

.PHONY: test-checked-contracts test-checked-contracts-admission
test-checked-contracts: build/cesta
	python3 -B tests/checked_contracts.py

test-checked-contracts-admission: build/cesta test-checked-model
	python3 -B tests/checked_contracts.py --lean $(CHECKED_CONTRACT_TEST_FLAGS)

.PHONY: test-checked-foreign-abi
test-checked-foreign-abi: build/cesta
	python3 -B tests/checked_foreign_abi.py $(CHECKED_FOREIGN_ABI_TEST_FLAGS)

test-checked-flat-spans: build/cesta
	python3 -B tests/checked_flat_spans.py $(CHECKED_FLAT_SPANS_TEST_FLAGS)

test-checked-hints: build/cesta
	python3 -B tests/checked_hints.py

test-checked-libraries: build/cesta
	python3 -B tests/checked_libraries.py

test-checked-imports: build/cesta
	python3 -B tests/checked_imports.py

test-checked-model: build/cesta
	python3 -B tests/lean_contracts.py --checked-only $(LEAN_TEST_FLAGS)

test-checked-admission: build/cesta test-checked-model
	python3 -B tests/checked_admission.py $(CHECKED_ADMISSION_TEST_FLAGS)

test-checked-sanitizers: build/cesta
	python3 -B tests/checked_core.py --sanitizers
	python3 -B tests/checked_libraries.py --sanitizers
	python3 -B tests/checked_spans.py --sanitizers

test-checked-generated: build/cesta test-checked-model
	python3 -B tests/checked_fuzz.py $(CHECKED_GENERATED_TEST_FLAGS)

test-tiers:
	python3 -B tests/test_tiers.py

# Test tiers. check is bounded local smoke and refusal coverage with no
# external corpus or Lean build; test is the normal regression suite over both
# native compilers; qualify runs every gate, including corpora, compiler
# matrices and actual-data Lean admissions. test_tiers.py keeps every
# previously required gate inside qualify.
CHECK_GATES := test-tiers test-foundation test-formatting test-source-core test-pp-core test-qualification-controls test-ownership-smoke test-ownership-admission-cache \
	test-reference test-wire test-literal-bytes test-coverage test-presentations test-presentation-coverage \
	test-unicode-names test-source-driver test-driver test-macro-prescan test-macro-definition-ports \
	test-macro-export test-macro-program-export test-export-counters test-layouts test-layout-edges test-tables test-table-accessors test-enum-use test-protocols test-protocol-loops test-region-admission \
	test-checked-core test-checked-libraries test-checked-spans test-checked-contracts \
	test-json-diagnostics test-project-check test-project-audit test-plain-c-sidecar test-project-lock
TEST_GATES := $(CHECK_GATES) test-c test-modules test-semantics test-compiler-builds test-gnu-extensions test-half-floats test-ownership-core test-ownership-arrays test-ownership-nullable-loops test-ownership-switch test-ownership-unchecked test-ownership-runtime test-ownership-views test-ownership-buffers test-ownership-frame test-checked-hints test-protocol-certificates test-protocol-call-once \
	test-ownership-control-flow \
	test-checked-imports test-checked-flat-spans test-checked-foreign-abi test-checked-operations test-jit-check test-pp-macro-reads test-ownership-record-results test-ownership-record-values test-ownership-whole-views test-ownership-callbacks test-ownership-interfaces test-ownership-link test-ownership-refinement test-ownership-callback-interfaces test-ownership-abi test-ownership-counted test-package-wraps test-package-lean \
	test-native-authoring test-one-language test-project-build test-macro-engine test-macro-native-names test-macro-types test-macro-narrowing \
	test-macro-worklists test-macro-records test-macro-sizes test-macro-probes test-provenance-core test-field-references test-record-visitors test-user-standalone test-region-debug test-c-printer test-examples \
	test-compact-examples test-grammar-trees test-whole-program-trees test-presentation-driver \
	test-presentation-semantics test-build-dependencies
QUALIFY_GATES := $(TEST_GATES) test-compiler-sanitizers test-corpora test-c11parser test-lean test-macro-admission \
	test-ownership-control-flow-admission \
	test-macro-port-admission test-metadata test-conflict-admission test-schema-extension-admission \
	test-type-admission test-presentation-admission test-presentation-corpora test-semantic-corpora \
	test-pp-corpora test-provenance-corpora test-mutants test-petta test-portable-readers test-workbench \
	test-source test-export-counters-cetta test-export-admission test-layout-admission test-layout-cetta \
	test-layout-sanitizers test-layout-bridge test-layout-model test-operation-audit test-operation-model \
	test-operations test-operation-proposal test-table-model test-table-admission test-operation-protocol \
	test-protocol-model test-protocol-admission test-protocol-loop-admission test-protocol-bound-resources test-checked-model test-checked-admission test-checked-sanitizers test-checked-generated \
	test-ownership-model test-ownership-admission test-ownership-admission-cache-integration test-ownership-views-admission test-ownership-staging test-ownership-switch-exhaustive test-ownership-arrays-admission test-ownership-nullable-loops-admission test-checked-spans-admission test-checked-contracts-admission test-checked-operations-admission test-ownership-record-results-admission test-ownership-record-values-admission test-ownership-whole-views-admission test-ownership-callbacks-admission test-ownership-interfaces-admission test-ownership-refinement-admission test-ownership-callback-interfaces-admission test-ownership-counted-admission test-macro-records-admission test-tcalc-event-view test-tcalc-recorded-cursor

.PHONY: test-table-accessors test-enum-use test-region-admission
test-table-accessors: build/cesta
	python3 -B tests/table_accessors.py

test-enum-use: build/cesta
	python3 -B tests/enum_use.py

test-region-admission: build/cesta
	python3 -B tests/region_admission.py

.PHONY: test-jit-check
test-jit-check: build/cesta
	python3 -B tests/jit_check.py

.PHONY: test-pp-macro-reads
test-pp-macro-reads: build/cesta
	python3 -B tests/pp_macro_reads.py

.PHONY: test-ownership-smoke test-ownership-core test-ownership-switch test-ownership-runtime test-ownership-model test-ownership-admission test-ownership-views test-ownership-buffers test-ownership-frame test-ownership-views-admission test-ownership-staging
test-ownership-smoke: build/cesta
	python3 -B tests/ownership_core.py --quick --output build/ownership-smoke.json

test-ownership-core: build/cesta
	python3 -B tests/ownership_core.py

.PHONY: test-ownership-arrays
test-ownership-arrays: build/cesta
	python3 -B tests/ownership_arrays.py --cesta build/cesta --runtime

.PHONY: test-ownership-nullable-loops
test-ownership-nullable-loops: build/cesta
	python3 -B tests/ownership_nullable_loops.py --cesta build/cesta

.PHONY: test-ownership-arrays-admission test-ownership-nullable-loops-admission
test-ownership-arrays-admission: build/cesta test-ownership-model
	python3 -B tests/ownership_arrays.py --cesta build/cesta --admit

test-ownership-nullable-loops-admission: build/cesta test-ownership-model
	python3 -B tests/ownership_nullable_loops.py --cesta build/cesta --admit

test-ownership-switch: build/cesta
	python3 -B tests/ownership_switch.py

.PHONY: test-ownership-record-results test-ownership-record-results-admission
test-ownership-record-results: build/cesta
	python3 -B tests/ownership_record_results.py

test-ownership-record-results-admission: build/cesta test-ownership-model
	python3 -B tests/ownership_record_results.py --admit

.PHONY: test-ownership-record-values test-ownership-record-values-admission
test-ownership-record-values: build/cesta
	python3 -B tests/ownership_record_values.py

test-ownership-record-values-admission: build/cesta test-ownership-model
	python3 -B tests/ownership_record_values.py --admit

.PHONY: test-ownership-whole-views test-ownership-whole-views-admission
.PHONY: test-ownership-control-flow test-ownership-control-flow-admission
test-ownership-control-flow: build/cesta
	python3 -B tests/ownership_control_flow.py

test-ownership-control-flow-admission: build/cesta test-ownership-model
	python3 -B tests/ownership_control_flow.py --admit

test-ownership-whole-views: build/cesta
	python3 -B tests/ownership_whole_views.py

test-ownership-whole-views-admission: build/cesta test-ownership-model
	python3 -B tests/ownership_whole_views.py --admit

.PHONY: test-ownership-interfaces test-ownership-interfaces-admission
test-ownership-interfaces: build/cesta
	python3 -B tests/ownership_interfaces.py

test-ownership-interfaces-admission: build/cesta test-ownership-model
	python3 -B tests/ownership_interfaces.py --admit

.PHONY: test-ownership-link test-json-diagnostics test-project-check test-project-audit test-plain-c-sidecar test-project-lock test-package-wraps
test-ownership-link: build/cesta
	python3 -B tests/ownership_link.py

test-json-diagnostics: build/cesta
	python3 -B tests/json_diagnostics.py

test-project-check: build/cesta
	python3 -B tests/project_check.py

test-project-audit: build/cesta
	python3 -B tests/project_audit.py

test-plain-c-sidecar: build/cesta
	python3 -B tests/plain_c_sidecar.py

test-project-lock: build/cesta
	python3 -B tests/project_lock.py

test-package-wraps: build/cesta
	python3 -B tests/package_wraps.py

.PHONY: test-ownership-counted test-ownership-counted-admission test-package-lean
test-ownership-counted: build/cesta
	python3 -B tests/ownership_counted.py

test-ownership-counted-admission: build/cesta test-ownership-model
	python3 -B tests/ownership_counted.py --admit

test-package-lean: build/cesta
	python3 -B tests/lean_package.py

.PHONY: test-ownership-refinement test-ownership-refinement-admission test-ownership-callback-interfaces test-ownership-callback-interfaces-admission
test-ownership-refinement: build/cesta
	python3 -B tests/ownership_refinement.py

test-ownership-refinement-admission: build/cesta test-ownership-model
	python3 -B tests/ownership_refinement.py --admit

test-ownership-callback-interfaces: build/cesta
	python3 -B tests/ownership_callback_interfaces.py

test-ownership-callback-interfaces-admission: build/cesta test-ownership-model
	python3 -B tests/ownership_callback_interfaces.py --admit

.PHONY: test-ownership-callbacks test-ownership-callbacks-admission
test-ownership-callbacks: build/cesta
	python3 -B tests/ownership_callbacks.py

test-ownership-callbacks-admission: build/cesta test-ownership-model
	python3 -B tests/ownership_callbacks.py --admit

.PHONY: test-ownership-abi
test-ownership-abi: build/cesta
	python3 -B tests/ownership_abi.py

.PHONY: test-checked-operations test-checked-operations-admission
test-checked-operations: build/cesta
	python3 -B tests/checked_operations.py

test-checked-operations-admission: build/cesta test-checked-model
	python3 -B tests/checked_operations.py --admit $(CHECKED_OPERATIONS_TEST_FLAGS)

# Optional live consumer; the ordinary Cesta build has no tcalc dependency.
.PHONY: test-tcalc-event-view
test-tcalc-event-view: build/cesta test-ownership-model
	python3 -B tests/tcalc_event_view.py --admit $(TCALC_EVENT_VIEW_TEST_FLAGS)

.PHONY: test-tcalc-recorded-cursor
test-tcalc-recorded-cursor: build/cesta test-ownership-model
	python3 -B tests/tcalc_recorded_cursor.py --admit $(TCALC_CURSOR_TEST_FLAGS)

.PHONY: test-ownership-unchecked
test-ownership-unchecked: build/cesta
	python3 -B tests/ownership_unchecked.py --cesta build/cesta

test-ownership-runtime: build/cesta
	python3 -B tests/ownership_runtime.py

test-ownership-views: build/cesta
	python3 -B tests/ownership_views.py

# Counted buffers (ownership/INTERFACE.txt): the accepted program under each C
# compiler, and every refusal for its reason.
test-ownership-buffers: build/cesta
	sh tests/ownership_buffers.sh build/cesta

test-ownership-frame: build/cesta
	sh tests/ownership_frame.sh build/cesta

test-ownership-views-admission: build/cesta test-ownership-model test-checked-model
	python3 -B tests/ownership_views.py --admit --output build/ownership-views-admission

test-ownership-model: build/cesta
	python3 -B tests/lean_contracts.py --ownership-only --output build/ownership-model

OWNERSHIP_ADMISSION_JOBS ?= 1
test-ownership-admission: build/cesta test-ownership-model
	python3 -B tests/ownership_admission.py --jobs $(OWNERSHIP_ADMISSION_JOBS)

.PHONY: test-ownership-admission-cache
test-ownership-admission-cache:
	python3 -B tests/ownership_admission_cache.py

.PHONY: test-ownership-admission-cache-integration
test-ownership-admission-cache-integration: build/cesta test-ownership-model
	python3 -B tests/ownership_admission_cache.py --integration

test-ownership-staging: build/cesta test-ownership-model
	python3 -B tests/ownership_staging.py

.PHONY: check test qualify
check: $(CHECK_GATES)
test: $(TEST_GATES)
qualify: $(QUALIFY_GATES)

.PHONY: test-compiler-sanitizers
test-compiler-sanitizers: build/cesta
	python3 -B tests/compiler_builds.py --sanitizers-only

.PHONY: test-ownership-switch-exhaustive
test-ownership-switch-exhaustive: build/cesta test-ownership-model
	python3 -B tests/ownership_switch_exhaustive.py

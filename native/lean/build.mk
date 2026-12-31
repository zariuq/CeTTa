# Lean's kernel, its receipts and the library lib_lean. An export is a stream
# of JSON values, so all of it is built with the JSON reader and only with it.
LEAN_BUILD_DIR := runtime/lean
$(LEAN_BUILD_DIR):
	@mkdir -p $@

ifeq ($(ENABLE_JSON_GSLT),1)
LEAN_MM0_INCLUDE := runtime/generated/lean_mm0.inc
$(LEAN_MM0_INCLUDE): $(JSON_SOURCE_EMBED_TOOL_V1) lib/proof/Lean.mm0 lib/proof/Lean.mmb
	@mkdir -p $(@D)
	@set -eu; tmp=$$(mktemp "$@.XXXXXX"); trap 'rm -f "$$tmp"' EXIT; \
	$(JSON_SOURCE_EMBED_TOOL_V1) "$$tmp" lean_mm0 lib/proof/Lean.mm0 lean_mmb lib/proof/Lean.mmb; \
	mv "$$tmp" "$@"
$(foreach variant,o stage0.o runtime-stats.o,native/lean/lean_receipt.$(BUILD_OBJ_TAG).$(variant)): $(LEAN_MM0_INCLUDE)
SRC += native/lean/lean_cetta_module.c \
       native/lean/lean_expr.c native/lean/lean_level.c native/lean/lean_ndjson.c native/lean/lean_qdag.c \
       native/lean/lean_input.c native/lean/lean_parallel.c native/lean/lean_history.c \
       native/lean/lean_admit.c native/lean/lean_diagnose.c native/lean/lean_inductive.c native/lean/lean_literal.c \
       native/lean/lean_eval.c native/lean/lean_place.c native/lean/lean_value.c native/lean/lean_reduce.c native/lean/lean_evidence.c \
       native/lean/lean_observe.c native/lean/lean_search.c

# The comparison implementation is available only to differential tests.
LEAN_COMPARISON_SRC := native/lean/lean_fast_core.c native/lean/lean_fast_check.c native/lean/lean_fast_inductive.c \
       native/lean/lean_fast_lit.c native/lean/lean_fast_observe.c native/lean/lean_fast_diagnose.c \
       native/lean/lean_fast_explain.c native/lean/lean_fast_parse.c native/lean/lean_fast_trace.c
LEAN_COMPARISON_OBJ = $(patsubst %.c,%.$(BUILD_OBJ_TAG)$(if $(filter 1,$(ENABLE_RUNTIME_STATS)),.runtime-stats,).o,$(LEAN_COMPARISON_SRC))
-include $(LEAN_COMPARISON_OBJ:.o=.d)

SRC += native/lean/lean_receipt.c native/lean/lean_encoding.c native/lean/lean_mm0_world.c \
       native/lean/lean_mm0_proof.c native/lean/lean_mm0_binding.c native/lean/lean_mm0_levels.c \
       native/lean/lean_mm0_projection.c native/lean/lean_mm0_literal.c

.PHONY: test-lean-computed-controls test-lean-computed-controls-nested test-lean-perf-ladder test-lean-evidence test-lean-kernel test-lean-receipts
.PHONY: test-lean-metta-kernel test-lean-metta-kernel-faults test-lean-metta-definition
.PHONY: test-lean-metta-proof lean-petta-definition-runner test-native-lean-host regenerate-lean-receipt-theory
LEAN_EVIDENCE_CHECK = $(LEAN_BUILD_DIR)/kernel-evidence.$(BUILD_OBJ_TAG)$(if $(filter 1,$(ENABLE_RUNTIME_STATS)),.runtime-stats,)
test-lean-kernel: $(BIN) | $(LEAN_BUILD_DIR)
	$(CC) $(CPPFLAGS) $(CFLAGS) tests/lean/test_kernel_evidence.c \
		$(filter-out src/main.%,$(CONFIG_BIN_OBJ)) $(LDFLAGS) -o $(LEAN_EVIDENCE_CHECK)
	$(LEAN_EVIDENCE_CHECK)
	python3 tests/lean/check_kernel.py "$(abspath $(BIN))" "$(abspath $(METTAPEDIA_LEAN_CHECKOUT)/../..)" \
		--controls "$(abspath $(LEAN_EVIDENCE_CHECK))" \
		$(if $(LEAN_ARENA_SUITE),--arena "$(LEAN_ARENA_SUITE)")
	python3 tests/lean/test_parallel_waves.py "$(abspath $(BIN))"
	python3 tests/lean/test_inductive_order.py "$(abspath $(BIN))"
	python3 tests/lean/test_ndjson_reader.py "$(abspath $(BIN))"
	python3 tests/lean/test_observe_cycle_leak.py "$(abspath $(BIN))"
	python3 tests/lean/test_observe_soundness.py "$(abspath $(BIN))"
	python3 tests/lean/test_no_limits.py "$(abspath $(BIN))"
	"$(abspath $(BIN))" --no-results --lang petta tests/lean/check_compact.metta "$(abspath $(BIN))"

LEAN_CHANGE_TEST = $(LEAN_BUILD_DIR)/changing-input.$(BUILD_OBJ_TAG)
.PHONY: test-lean-changing-input
test-lean-kernel: test-lean-changing-input
test-lean-changing-input: $(BIN) tests/lean/test_ndjson_changing_input.c | $(LEAN_BUILD_DIR)
	@set -e; if printf '%s\n' '#define _GNU_SOURCE' '#include <stdio.h>' \
		'FILE *test_cookie(void) { cookie_io_functions_t x = {0}; off64_t n = 0;' \
		'return fopencookie(&n, "r", x); }' | \
		$(CC) $(CFLAGS) -x c -fsyntax-only - >/dev/null 2>&1; then \
		$(CC) $(CPPFLAGS) $(CFLAGS) tests/lean/test_ndjson_changing_input.c \
			$(filter-out src/main.%,$(CONFIG_BIN_OBJ)) $(LDFLAGS) -o $(LEAN_CHANGE_TEST); \
		$(LEAN_CHANGE_TEST); \
	else echo 'SKIP changing-input stream fixture requires fopencookie and off64_t'; fi

# Diagnostic only. Read export syntax and copy complete dependency closures.
LEAN_CLOSURE = $(LEAN_BUILD_DIR)/lean-closure
LEAN_CLOSURE_PROGRAM ?= $(or $(PROOF_CHECKER_DIR),runtime/checkers)/lean.inferences.tcalc
.PHONY: lean-closure test-lean-closure
lean-closure: $(BIN) tools/lean_arena/closure.c | $(LEAN_BUILD_DIR)
	$(CC) $(CPPFLAGS) $(CFLAGS) tools/lean_arena/closure.c \
		$(filter-out src/main.%,$(CONFIG_BIN_OBJ)) $(LDFLAGS) -o $(LEAN_CLOSURE)

test-lean-closure: lean-closure $(LEAN_CLOSURE_PROGRAM)
	@set -eu; tmp=$$(mktemp -d "$(abspath $(LEAN_BUILD_DIR))/closure.XXXXXX"); \
	trap 'rm -f "$$tmp"/*.ndjson; rmdir "$$tmp"' EXIT; \
	"$(abspath $(BIN))" --no-results --lang petta tests/lean/closure/check.metta \
		"$(abspath $(LEAN_CLOSURE))" "$(abspath $(LEAN_CLOSURE_PROGRAM))" "$(abspath $(BIN))" "$$tmp"

# Independent test readers. Neither adapter is linked into the CLI.
.PHONY: test-lean-readers
LEAN_REPLAY_TEST := $(LEAN_BUILD_DIR)/reader-replay.$(BUILD_OBJ_TAG)
LEAN_LIBRARY_TEST := $(LEAN_BUILD_DIR)/library-rollback.$(BUILD_OBJ_TAG)
test-lean-readers: $(BIN) $(LEAN_COMPARISON_OBJ) | $(LEAN_BUILD_DIR)
	$(CC) $(CPPFLAGS) $(CFLAGS) -Inative/lean tests/lean/test_library_rollback.c tests/lean/lean_library.c \
		$(filter-out src/main.%,$(CONFIG_BIN_OBJ)) $(LEAN_COMPARISON_OBJ) $(LDFLAGS) -o $(LEAN_LIBRARY_TEST)
	$(LEAN_LIBRARY_TEST) tests/lean/metta_kernel/data/small.ndjson
	$(CC) $(CPPFLAGS) $(CFLAGS) -Inative/lean tests/lean/test_fast_replay.c tests/lean/lean_trace_replay.c \
		$(filter-out src/main.% native/lean/lean_input.%,$(CONFIG_BIN_OBJ)) $(LEAN_COMPARISON_OBJ) $(LDFLAGS) -o $(LEAN_REPLAY_TEST)
	$(LEAN_REPLAY_TEST) --neg-tests tests/lean/metta_kernel/data/small.ndjson

test-lean-receipts: $(BIN)
	python3 tests/lean/check_receipt_theory.py "$(abspath $(METTAPEDIA_LEAN_CHECKOUT)/../..)"
	python3 tests/lean/check_receipts.py "$(abspath $(BIN))" "$(abspath $(METTAPEDIA_LEAN_CHECKOUT)/../..)" \
		$(if $(LEAN_ARENA_SUITE),--arena "$(LEAN_ARENA_SUITE)") \
		$(if $(MM0_CHECKER),--stock "$(MM0_CHECKER)") $(if $(LEAN_CLAIMS),--claims "$(LEAN_CLAIMS)")

regenerate-lean-receipt-theory:
	python3 tests/lean/check_receipt_theory.py "$(abspath $(METTAPEDIA_LEAN_CHECKOUT)/../..)" --write

test-lean-evidence: $(BIN)
	python3 tests/lean/check_evidence.py "$(abspath $(BIN))" "$(abspath $(METTAPEDIA_LEAN_CHECKOUT)/../..)"

test-lean-metta-kernel: $(BIN)
	python3 -B tests/lean/metta_kernel/test_export_verdicts.py
	PYTHONDONTWRITEBYTECODE=1 python3 tests/lean/metta_kernel/check_lean_text.py
	python3 tests/lean/metta_kernel/check_lean_kernel.py "$(abspath $(BIN))"

test-lean-metta-definition test-lean-metta-proof: lean-petta-definition-runner
	python3 -B tests/lean/metta_kernel/check_definition.py "$(abspath $(BIN))" runtime/definitions/petta-text/run \
		$(if $(filter test-lean-metta-proof,$@),--lean-package "$(abspath $(METTAPEDIA_LEAN_CHECKOUT))")

lean-petta-definition-runner: $(BIN)
	sh tools/definition_build.sh langdef/definitions/PeTTaText.module runtime/definitions/petta-text "$(abspath $(BIN))"

test-lean-metta-kernel-faults: $(BIN)
	python3 tests/lean/metta_kernel/check_lean_kernel.py "$(abspath $(BIN))" --broken
	python3 tests/lean/metta_kernel/check_lean_kernel.py "$(abspath $(BIN))" \
		--model "$(abspath $(METTAPEDIA_LEAN_CHECKOUT))/.lake/build/bin/pettaRun"

test-lean-computed-controls-nested: $(BIN)
	python3 tests/lean/check_computed_controls.py "$(abspath $(BIN))" "$(abspath $(METTAPEDIA_LEAN_CHECKOUT)/../..)" --nested --telescopes

test-lean-computed-controls: $(BIN)
	python3 tests/lean/check_computed_controls.py "$(abspath $(BIN))" "$(abspath $(METTAPEDIA_LEAN_CHECKOUT)/../..)" --quotients --literals

test-lean-perf-ladder: $(BIN)
	python3 tests/lean/perf_ladder.py "$(abspath $(BIN))" "$(abspath $(METTAPEDIA_LEAN_CHECKOUT)/../..)" \
		$(if $(LEAN_ARENA_CHECKER),--archive-leanchecker "$(LEAN_ARENA_CHECKER)") \
		$(if $(LEAN_ARENA_ARCHIVE),--archive "$(LEAN_ARENA_ARCHIVE)",$(if $(LEAN_ARENA_TUTORIALS),--archive "$(LEAN_ARENA_TUTORIALS)"))

# The reader that states the declarations of an export, and the axioms on which they rest.
.PHONY: test-lean-statements
SUITE_CORRECTNESS_GATES += test-lean-statements
test-lean-statements: $(BIN) | $(LEAN_BUILD_DIR)
	@set -eu; for part in statements axioms; do \
		out=$$(cd tests/lean/$$part && "$(abspath $(BIN))" --no-results --lang petta lean_$$part.metta) || \
			{ printf '%s\n' "$$out" | tail -n 3; exit 1; }; \
		echo "PASS Lean $$part: $$(printf '%s\n' "$$out" | grep -c '^is ') tests"; \
	done

test-native-lean-host: $(BIN)
	python3 tests/lean/test_lean_host.py $(abspath $(BIN))
	PYTHONDONTWRITEBYTECODE=1 python3 tests/lean/test_modular_receipts.py
endif

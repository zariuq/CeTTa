# The standalone and compiled drivers share a decoder, session and catalogue.
LEAN_RULES_SRC_DIR := native/tcalc/reference/lean_rules
LEAN_TCALC_OBJ_DIR := runtime/lean

LEAN_COMPILED ?= 1
LEAN_SHARED_NAMES := lean_rules_format lean_ndjson_facts tcalc_wam_dispatch lean_tcalc_session
ifeq ($(LEAN_COMPILED),0)
LEAN_SHARED_NAMES += tcalc_fast_vm lean_tcalc_fast_execution
endif
LEAN_SHARED_OBJS := $(addprefix $(LEAN_TCALC_OBJ_DIR)/,$(addsuffix .$(BUILD_OBJ_TAG).o,$(LEAN_SHARED_NAMES)))
LEAN_TCALC_PREBUILT := $(TCALC_LINK)

LEAN_TCALC_INCLUDES := -I$(TCALC_REF_DIR) -I$(LEAN_RULES_SRC_DIR) \
	-DCETTA_LEAN_RULES_REL_PATH=\"$(LEAN_RULES_SRC_DIR)/lean_kernel.tcalc\"

SRC += native/lean/lean_cli.c native/lean/lean_cetta_module.c
ifeq ($(ENABLE_JSON_GSLT),1)
LEAN_MM0_INCLUDE := runtime/generated/lean_mm0.inc
$(LEAN_MM0_INCLUDE): $(JSON_SOURCE_EMBED_TOOL_V1) lib/proof/Lean.mm0 lib/proof/Lean.mmb
	@mkdir -p $(@D)
	@set -eu; tmp=$$(mktemp "$@.XXXXXX"); trap 'rm -f "$$tmp"' EXIT; \
	$(JSON_SOURCE_EMBED_TOOL_V1) "$$tmp" lean_mm0 lib/proof/Lean.mm0 lean_mmb lib/proof/Lean.mmb; \
	mv "$$tmp" "$@"
$(foreach variant,o stage0.o runtime-stats.o,native/lean/lean_receipt.$(BUILD_OBJ_TAG).$(variant)): $(LEAN_MM0_INCLUDE)
SRC += native/lean/lean_authored.c \
       native/lean/lean_expr.c native/lean/lean_level.c native/lean/lean_input.c native/lean/lean_history.c \
       native/lean/lean_admit.c native/lean/lean_diagnose.c native/lean/lean_inductive.c native/lean/lean_literal.c \
       native/lean/lean_eval.c native/lean/lean_reduce.c native/lean/lean_evidence.c \
       native/lean/lean_observe.c native/lean/lean_program.c native/lean/lean_search.c
SRC += native/lean/lean_receipt.c native/lean/lean_encoding.c native/lean/lean_mm0_world.c \
       native/lean/lean_mm0_proof.c native/lean/lean_mm0_binding.c native/lean/lean_mm0_levels.c \
       native/lean/lean_mm0_projection.c native/lean/lean_mm0_literal.c

.PHONY: test-lean-authored test-lean-authored-nested test-lean-perf-ladder test-lean-evidence test-lean-kernel test-lean-receipts
.PHONY: test-lean-metta-kernel test-lean-metta-kernel-faults test-lean-metta-definition
.PHONY: test-lean-metta-proof lean-petta-definition-runner
LEAN_EVIDENCE_CHECK = $(LEAN_TCALC_OBJ_DIR)/kernel-evidence.$(BUILD_OBJ_TAG)$(if $(filter 1,$(ENABLE_RUNTIME_STATS)),.runtime-stats,)
test-lean-kernel: $(BIN)
	$(CC) $(CPPFLAGS) $(CFLAGS) tests/lean/test_kernel_evidence.c \
		$(filter-out src/main.%,$(CONFIG_BIN_OBJ)) $(LDFLAGS) -o $(LEAN_EVIDENCE_CHECK)
	$(LEAN_EVIDENCE_CHECK)
	python3 tests/lean/check_kernel.py "$(abspath $(BIN))" "$(abspath $(METTAPEDIA_LEAN_CHECKOUT)/../..)" \
		--controls "$(abspath $(LEAN_EVIDENCE_CHECK))" \
		$(if $(LEAN_ARENA_SUITE),--arena "$(LEAN_ARENA_SUITE)")

test-lean-receipts: $(BIN)
	python3 tests/lean/check_receipts.py "$(abspath $(BIN))" "$(abspath $(METTAPEDIA_LEAN_CHECKOUT)/../..)" \
		$(if $(LEAN_ARENA_SUITE),--arena "$(LEAN_ARENA_SUITE)") \
		$(if $(MM0_CHECKER),--stock "$(MM0_CHECKER)") $(if $(LEAN_CLAIMS),--claims "$(LEAN_CLAIMS)")

test-lean-evidence: $(BIN)
	python3 tests/lean/check_evidence.py "$(abspath $(BIN))" "$(abspath $(METTAPEDIA_LEAN_CHECKOUT)/../..)"

test-lean-metta-kernel: $(BIN)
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

test-lean-authored-nested: $(BIN)
	python3 tests/lean/check_authored.py "$(abspath $(BIN))" "$(abspath $(METTAPEDIA_LEAN_CHECKOUT)/../..)" --nested --telescopes

test-lean-authored: $(BIN)
	python3 tests/lean/check_authored.py "$(abspath $(BIN))" "$(abspath $(METTAPEDIA_LEAN_CHECKOUT)/../..)" --quotients --literals \
		$(if $(LEAN_ARENA_TUTORIALS),--tutorials "$(LEAN_ARENA_TUTORIALS)")

test-lean-perf-ladder: $(BIN)
	python3 tests/lean/perf_ladder.py "$(abspath $(BIN))" "$(abspath $(METTAPEDIA_LEAN_CHECKOUT)/../..)" \
		$(if $(LEAN_ARENA_ARCHIVE),--archive "$(LEAN_ARENA_ARCHIVE)",$(if $(LEAN_ARENA_TUTORIALS),--archive "$(LEAN_ARENA_TUTORIALS)"))
endif
LEAN_SHARED_ARCHIVE := $(LEAN_TCALC_OBJ_DIR)/liblean_tcalc.$(BUILD_OBJ_TAG)$(if $(filter 1,$(LEAN_COMPILED)),.compiled).a
# The solver is a member as well. It needs the table of the core, so a program that uses neither must
# link without both. Its machine code needs nothing and is named weakly, which fetches no member.
LDFLAGS += $(LEAN_SHARED_ARCHIVE) $(TCALC_SOLVER_IMAGES)
BRIDGE_DEPS += $(LEAN_SHARED_ARCHIVE)

LEAN_COMPILED_SOURCE ?= native/lean/generated/lean_kernel_program.c
ifeq ($(LEAN_COMPILED),1)
SRC += native/lean/lean_compiled.c
LEAN_COMPILED_PROGRAM := $(LEAN_TCALC_OBJ_DIR)/lean_kernel_program.$(BUILD_OBJ_TAG).o
LEAN_CATALOGUE_SCHEMA ?= native/tcalc/reference/TcalcCatalogue.module
$(LEAN_COMPILED_PROGRAM): $(LEAN_COMPILED_SOURCE) native/tcalc/tcalc_compiled.h native/tcalc/tcalc_core.h | $(LEAN_TCALC_OBJ_DIR)
	$(CC) $(TCALC_PIC_CFLAGS) -std=c11 -O0 -Wall -Wextra $(WERROR_FLAG) -Inative/tcalc -MMD -MP -c $< -o $@
endif

# The generated catalogue embeds TcRule initializers. A change to a
# transitive header such as tcalc_core.h must also rebuild that catalogue.
$(LEAN_SHARED_OBJS) $(LEAN_COMPILED_PROGRAM): native/lean/build.mk $(TCALC_VENDOR_LOCK)
-include $(LEAN_SHARED_OBJS:.o=.d) $(LEAN_COMPILED_PROGRAM:.o=.d)

native/lean/%.o: CFLAGS += $(LEAN_TCALC_INCLUDES)
native/lean/lean_cli.$(BUILD_OBJ_TAG).stage0.o \
native/lean/lean_cli.$(BUILD_OBJ_TAG).o \
native/lean/lean_cli.$(BUILD_OBJ_TAG).runtime-stats.o: | $(LEAN_SHARED_ARCHIVE)

$(LEAN_TCALC_OBJ_DIR):
	@mkdir -p $@

$(LEAN_TCALC_OBJ_DIR)/%.$(BUILD_OBJ_TAG).o: $(LEAN_RULES_SRC_DIR)/%.c \
		$(LEAN_RULES_SRC_DIR)/lean_rules_format.h \
		$(LEAN_RULES_SRC_DIR)/lean_ndjson_facts.h \
		$(LEAN_RULES_SRC_DIR)/tcalc_wam_dispatch.h \
		$(LEAN_RULES_SRC_DIR)/tcalc_fast_vm.h \
		$(LEAN_RULES_SRC_DIR)/lean_tcalc_execution.h \
		$(LEAN_RULES_SRC_DIR)/lean_tcalc_session.h \
		native/tcalc/tcalc_solver.h | $(LEAN_TCALC_OBJ_DIR)
	$(CC) $(TCALC_PIC_CFLAGS) -O2 -std=c11 -Wall -Wextra $(WERROR_FLAG) $(LEAN_TCALC_INCLUDES) -MMD -MP -c $< -o $@

$(LEAN_SHARED_ARCHIVE): $(LEAN_SHARED_OBJS) $(LEAN_COMPILED_PROGRAM) $(LEAN_TCALC_PREBUILT) native/lean/build.mk | $(LEAN_TCALC_OBJ_DIR)
	@set -eu; work=$$(mktemp -d "$(@D)/.lean-archive.XXXXXX"); \
	trap 'rm -f "$$work/archive"; rmdir "$$work"' EXIT; \
	$(AR) rcs "$$work/archive" $(LEAN_SHARED_OBJS) $(LEAN_COMPILED_PROGRAM) \
		$(filter-out $(TCALC_SOLVER_IMAGES),$(LEAN_TCALC_PREBUILT)); \
	mv "$$work/archive" "$@"

.PHONY: test-native-lean-host
LEAN_NUMERAL_CONTROL := $(LEAN_TCALC_OBJ_DIR)/numeral-receipts.$(BUILD_OBJ_TAG)
$(LEAN_NUMERAL_CONTROL): tests/lean/numeral_receipts.c $(LEAN_TCALC_OBJ_DIR)/lean_ndjson_facts.$(BUILD_OBJ_TAG).o \
		$(TCALC_TABLE) $(LEAN_TCALC_PREBUILT) | $(LEAN_TCALC_OBJ_DIR)
	$(CC) -std=c11 -O2 -Wall -Wextra -Werror $(LEAN_TCALC_INCLUDES) $(TCALC_TABLE_CFLAGS) $^ -o $@

test-native-lean-host: $(BIN) tests/lean/test_lean_host.py $(LEAN_NUMERAL_CONTROL)
	$(LEAN_NUMERAL_CONTROL)
	python3 tests/lean/test_lean_host.py $(abspath $(BIN)) $(if $(filter 1,$(LEAN_COMPILED)),--compiled) \
		$(if $(filter 1,$(ENABLE_JSON_GSLT)),,--legacy-only)
	PYTHONDONTWRITEBYTECODE=1 python3 tests/lean/test_modular_receipts.py

ifeq ($(LEAN_COMPILED),1)
.PHONY: test-native-lean-module test-native-matcher-plan
LEAN_PRODUCT_CONTROL := $(LEAN_TCALC_OBJ_DIR)/binary-product-control.$(BUILD_OBJ_TAG)
LEAN_PRODUCT_SOURCES := $(TCALC_CORE_SRC) $(addprefix native/tcalc/,tcalc_compiled.c tcalc_pool.c tcalc_binary.c)
$(LEAN_PRODUCT_CONTROL): tests/lean/binary_product_control.c $(LEAN_COMPILED_SOURCE) $(LEAN_PRODUCT_SOURCES) \
		native/tcalc/tcalc_binary.h native/tcalc/tcalc_compiled.h native/tcalc/tcalc_records.h $(TCALC_LINK) | $(LEAN_TCALC_OBJ_DIR)
	$(CC) -std=c11 -O0 -Wall -Wextra -Werror $(TCALC_TEST_INCLUDES) -I$(dir $(LEAN_COMPILED_SOURCE)) \
		tests/lean/binary_product_control.c $(LEAN_PRODUCT_SOURCES) $(TCALC_LINK) -o $@

.PHONY: test-tcalc-binary-product
test-tcalc-binary-product: $(LEAN_PRODUCT_CONTROL)
	$(LEAN_PRODUCT_CONTROL)

test-native-lean-host: test-native-lean-module test-tcalc-binary-product
TCALC_MATCHER_CHECK ?= $(shell command -v tcalc_check_matcher_plan 2>/dev/null)
test-native-matcher-plan: private PLAN_CHECK = --plan-checker "$(TCALC_MATCHER_CHECK)"
test-native-lean-module test-native-matcher-plan: $(BIN) $(RULEC_BIN) $(LEAN_PRODUCT_SOURCES) $(TCALC_LINK) \
		tests/lean/test_lean_module.py $(LEAN_RULES_SRC_DIR)/LeanKernel.module \
		tests/tcalc/modules/StagedInventory.module tests/tcalc/modules/staged_inventory.c
	@if [ "$@" = test-native-matcher-plan ] && [ ! -x "$(TCALC_MATCHER_CHECK)" ]; then \
		echo "Set TCALC_MATCHER_CHECK to the matcher plan checker" >&2; exit 1; fi
	PYTHONDONTWRITEBYTECODE=1 python3 tests/lean/test_lean_module.py $(abspath $(BIN)) $(RULEC_BIN) \
		$(LEAN_RULES_SRC_DIR) $(LEAN_CATALOGUE_SCHEMA) $(PLAN_CHECK) \
		--tcalc-link $(LEAN_PRODUCT_SOURCES) $(TCALC_LINK)
endif

ifeq ($(shell uname -m),x86_64)
LEAN_COVERAGE_TEST := $(LEAN_TCALC_OBJ_DIR)/verified_decision_coverage.$(BUILD_OBJ_TAG)
LEAN_COVERAGE_FALLBACK := $(LEAN_COVERAGE_TEST).fallback
$(LEAN_COVERAGE_TEST): tests/lean/verified_decision_coverage.c $(TCALC_TABLE) $(LEAN_TCALC_PREBUILT) | $(LEAN_TCALC_OBJ_DIR)
	$(CC) -std=c11 -O2 -Wall -Wextra -Werror -I$(TCALC_REF_DIR) $(TCALC_TABLE_CFLAGS) $^ -o $@
$(LEAN_COVERAGE_FALLBACK): tests/lean/verified_decision_coverage.c $(TCALC_TABLE) \
		$(addprefix $(TCALC_REF_BUILD_DIR)/,tcalc_solver.o tcalc_x86_core.o tcalc_x86_ext.o) | $(LEAN_TCALC_OBJ_DIR)
	$(CC) -std=c11 -O2 -Wall -Wextra -Werror -I$(TCALC_REF_DIR) $(TCALC_TABLE_CFLAGS) $^ -o $@
.PHONY: test-native-lean-coverage
test-native-lean-host: test-native-lean-coverage
test-native-lean-coverage: $(LEAN_COVERAGE_TEST) $(LEAN_COVERAGE_FALLBACK)
	$(LEAN_COVERAGE_TEST)
	$(LEAN_COVERAGE_FALLBACK)
endif

.PHONY: regen-lean-module
# A missing generated plan can be regenerated by the comparison build's
# ordinary module reader before the compiled checker itself can link.
LEAN_REGEN_READER = $(if $(wildcard $(LEAN_COMPILED_SOURCE)),$(BIN),$(LEAN_TCALC_OBJ_DIR)/module-reader.$(BUILD_OBJ_TAG))
LEAN_REGEN_COMPILED = $(if $(wildcard $(LEAN_COMPILED_SOURCE)),$(LEAN_COMPILED),0)
regen-lean-module: $(RULEC_BIN)
	$(MAKE) LEAN_COMPILED=$(LEAN_REGEN_COMPILED) BIN=$(LEAN_REGEN_READER) $(LEAN_REGEN_READER)
	python3 tools/rulec/regen_lean_module.py $(abspath $(LEAN_REGEN_READER)) $(RULEC_BIN) \
		$(LEAN_RULES_SRC_DIR)/LeanKernel.module $(LEAN_CATALOGUE_SCHEMA) $(LEAN_COMPILED_SOURCE)

.PHONY: bench-lean-repros
bench-lean-repros:
	$(MAKE) LEAN_COMPILED=1 BIN=$(LEAN_TCALC_OBJ_DIR)/bench-cetta.$(BUILD_OBJ_TAG) $(LEAN_TCALC_OBJ_DIR)/bench-cetta.$(BUILD_OBJ_TAG)
	python3 benchmarks/lean/run.py --cetta $(LEAN_TCALC_OBJ_DIR)/bench-cetta.$(BUILD_OBJ_TAG) $(LEAN_BENCH_ARGS)

.PHONY: bench-lean-compile
bench-lean-compile: $(BIN) $(RULEC_BIN)
	python3 benchmarks/lean/compile.py --cetta $(abspath $(BIN)) --rulec $(abspath $(RULEC_BIN)) --cc "$(CC)"

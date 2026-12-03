# The standalone and compiled drivers share a decoder, session and catalogue.
TCALC_REF_DIR ?= vendor/tcalc-reference
TCALC_REF_BUILD_DIR ?= runtime/lean/reference
LEAN_RULES_SRC_DIR := $(TCALC_REF_DIR)/lean_rules
LEAN_TCALC_OBJ_DIR := runtime/lean

LEAN_COMPILED ?= 1
LEAN_SHARED_NAMES := lean_rules_format lean_ndjson_facts tcalc_wam_dispatch lean_tcalc_session
ifeq ($(LEAN_COMPILED),0)
LEAN_SHARED_NAMES += tcalc_fast_vm lean_tcalc_fast_execution
endif
LEAN_SHARED_OBJS := $(addprefix $(LEAN_TCALC_OBJ_DIR)/,$(addsuffix .$(BUILD_OBJ_TAG).o,$(LEAN_SHARED_NAMES)))
LEAN_TCALC_PREBUILT := $(addprefix $(TCALC_REF_BUILD_DIR)/,tcalc_ref.o tcalc_engine.o)
ifeq ($(shell uname -m),x86_64)
LEAN_TCALC_PREBUILT += $(addprefix $(TCALC_REF_BUILD_DIR)/tcalc_x86_,core.o ext.o ho_v2.o queries.o eq.o)
endif

LEAN_TCALC_INCLUDES := -I$(TCALC_REF_DIR) -I$(LEAN_RULES_SRC_DIR) \
	-DCETTA_LEAN_RULES_REL_PATH=\"$(LEAN_RULES_SRC_DIR)/lean_kernel.tcalc\"

SRC += native/lean/lean_cli.c native/lean/lean_cetta_module.c
LEAN_SHARED_ARCHIVE := $(LEAN_TCALC_OBJ_DIR)/liblean_tcalc.$(BUILD_OBJ_TAG)$(if $(filter 1,$(LEAN_COMPILED)),.compiled).a
LDFLAGS += $(LEAN_SHARED_ARCHIVE) $(LEAN_TCALC_PREBUILT)
BRIDGE_DEPS += $(LEAN_SHARED_ARCHIVE)

LEAN_COMPILED_SOURCE ?= native/lean/generated/lean_kernel_program.c
ifeq ($(LEAN_COMPILED),1)
SRC += native/lean/lean_compiled.c
LEAN_COMPILED_PROGRAM := $(LEAN_TCALC_OBJ_DIR)/lean_kernel_program.$(BUILD_OBJ_TAG).o
LEAN_CATALOGUE_SCHEMA ?= $(TCALC_REF_DIR)/TcalcCatalogue.module
$(LEAN_COMPILED_PROGRAM): $(LEAN_COMPILED_SOURCE) native/tcalc/tcalc_compiled.h | $(LEAN_TCALC_OBJ_DIR)
	$(CC) -std=c11 -O0 -Wall -Wextra -Werror -Inative/tcalc -c $< -o $@
endif

native/lean/%.o: CFLAGS += $(LEAN_TCALC_INCLUDES)
native/lean/lean_cli.$(BUILD_OBJ_TAG).stage0.o \
native/lean/lean_cli.$(BUILD_OBJ_TAG).o \
native/lean/lean_cli.$(BUILD_OBJ_TAG).runtime-stats.o: | $(LEAN_SHARED_ARCHIVE)

$(LEAN_TCALC_OBJ_DIR):
	@mkdir -p $@

$(TCALC_REF_BUILD_DIR):
	@mkdir -p $@

$(TCALC_REF_BUILD_DIR)/tcalc_ref.o: $(TCALC_REF_DIR)/tcalc_ref.c \
		$(TCALC_REF_DIR)/tcalc_ref.h $(TCALC_REF_DIR)/tcalc_ref_internal.h \
		$(wildcard $(TCALC_REF_DIR)/x86/*_abi.h) | $(TCALC_REF_BUILD_DIR)
	$(CC) -std=c11 -O2 -Wall -Wextra -Werror -c $< -o $@

$(TCALC_REF_BUILD_DIR)/tcalc_engine.o: $(TCALC_REF_DIR)/tcalc_engine.c \
		$(TCALC_REF_DIR)/tcalc_engine.h $(TCALC_REF_DIR)/tcalc_ref.h $(TCALC_REF_DIR)/tcalc_ref_internal.h | $(TCALC_REF_BUILD_DIR)
	$(CC) -std=c11 -O2 -Wall -Wextra -Werror -c $< -o $@

$(TCALC_REF_BUILD_DIR)/tcalc_x86_ho_v2.o: $(TCALC_REF_DIR)/x86/tcalc_x86_ho.S

$(TCALC_REF_BUILD_DIR)/tcalc_x86_%.o: $(TCALC_REF_DIR)/x86/tcalc_x86_%.S | $(TCALC_REF_BUILD_DIR)
	$(CC) -c $< -o $@

$(LEAN_TCALC_OBJ_DIR)/%.$(BUILD_OBJ_TAG).o: $(LEAN_RULES_SRC_DIR)/%.c \
		$(LEAN_RULES_SRC_DIR)/lean_rules_format.h \
		$(LEAN_RULES_SRC_DIR)/lean_ndjson_facts.h \
		$(LEAN_RULES_SRC_DIR)/tcalc_wam_dispatch.h \
		$(LEAN_RULES_SRC_DIR)/tcalc_fast_vm.h \
		$(LEAN_RULES_SRC_DIR)/lean_tcalc_execution.h \
		$(LEAN_RULES_SRC_DIR)/lean_tcalc_session.h \
		$(TCALC_REF_DIR)/tcalc_ref.h $(TCALC_REF_DIR)/tcalc_engine.h | $(LEAN_TCALC_OBJ_DIR)
	$(CC) -O2 -std=c11 -Wall -Wextra -Werror $(LEAN_TCALC_INCLUDES) -c $< -o $@

$(LEAN_SHARED_ARCHIVE): $(LEAN_SHARED_OBJS) $(LEAN_COMPILED_PROGRAM) $(LEAN_TCALC_PREBUILT) | $(LEAN_TCALC_OBJ_DIR)
	@set -eu; work=$$(mktemp -d "$(@D)/.lean-archive.XXXXXX"); \
	trap 'rm -f "$$work/archive"; rmdir "$$work"' EXIT; \
	$(AR) rcs "$$work/archive" $(LEAN_SHARED_OBJS) $(LEAN_COMPILED_PROGRAM); \
	mv "$$work/archive" "$@"

.PHONY: test-native-lean-host
LEAN_NUMERAL_CONTROL := $(LEAN_TCALC_OBJ_DIR)/numeral-receipts.$(BUILD_OBJ_TAG)
$(LEAN_NUMERAL_CONTROL): tests/lean/numeral_receipts.c $(LEAN_TCALC_OBJ_DIR)/lean_ndjson_facts.$(BUILD_OBJ_TAG).o \
		$(LEAN_TCALC_PREBUILT) | $(LEAN_TCALC_OBJ_DIR)
	$(CC) -std=c11 -O2 -Wall -Wextra -Werror $(LEAN_TCALC_INCLUDES) $^ -o $@

test-native-lean-host: $(BIN) tests/lean/test_lean_host.py $(LEAN_NUMERAL_CONTROL)
	$(LEAN_NUMERAL_CONTROL)
	python3 tests/lean/test_lean_host.py $(abspath $(BIN)) $(if $(filter 1,$(LEAN_COMPILED)),--compiled)
	PYTHONDONTWRITEBYTECODE=1 python3 tests/lean/test_modular_receipts.py

ifeq ($(LEAN_COMPILED),1)
.PHONY: test-native-lean-module test-native-matcher-plan
LEAN_PRODUCT_CONTROL := $(LEAN_TCALC_OBJ_DIR)/binary-product-control.$(BUILD_OBJ_TAG)
LEAN_PRODUCT_SOURCES := $(addprefix native/tcalc/,tcalc_core.export.c tcalc_compiled.c tcalc_binder.c tcalc_pool.c tcalc_binary.c)
$(LEAN_PRODUCT_CONTROL): tests/lean/binary_product_control.c $(LEAN_COMPILED_SOURCE) $(LEAN_PRODUCT_SOURCES) \
		native/tcalc/tcalc_binary.h native/tcalc/tcalc_compiled.h native/tcalc/tcalc_records.h | $(LEAN_TCALC_OBJ_DIR)
	$(CC) -std=c11 -O0 -Wall -Wextra -Werror -Inative/tcalc -I$(dir $(LEAN_COMPILED_SOURCE)) \
		tests/lean/binary_product_control.c $(LEAN_PRODUCT_SOURCES) -o $@

.PHONY: test-tcalc-binary-product
test-tcalc-binary-product: $(LEAN_PRODUCT_CONTROL)
	$(LEAN_PRODUCT_CONTROL)

test-native-lean-host: test-native-lean-module test-tcalc-binary-product
test-native-lean-module: $(BIN) tests/lean/test_lean_module.py $(LEAN_RULES_SRC_DIR)/LeanKernel.module \
		tests/tcalc/modules/StagedInventory.module tests/tcalc/modules/staged_inventory.c
	$(MAKE) $(RULEC_BIN)
	PYTHONDONTWRITEBYTECODE=1 python3 tests/lean/test_lean_module.py $(abspath $(BIN)) $(RULEC_BIN) $(LEAN_RULES_SRC_DIR) $(LEAN_CATALOGUE_SCHEMA)

TCALC_MATCHER_CHECK ?= ../../tcalc/reference/lean/.lake/build/bin/tcalc_check_matcher_plan
test-native-matcher-plan: $(BIN) tests/lean/test_lean_module.py $(LEAN_RULES_SRC_DIR)/LeanKernel.module \
		tests/tcalc/modules/StagedInventory.module tests/tcalc/modules/staged_inventory.c
	$(MAKE) $(RULEC_BIN)
	PYTHONDONTWRITEBYTECODE=1 python3 tests/lean/test_lean_module.py $(abspath $(BIN)) $(RULEC_BIN) \
		$(LEAN_RULES_SRC_DIR) $(LEAN_CATALOGUE_SCHEMA) --plan-checker $(TCALC_MATCHER_CHECK)
endif

ifeq ($(shell uname -m),x86_64)
LEAN_COVERAGE_TEST := $(LEAN_TCALC_OBJ_DIR)/verified_decision_coverage.$(BUILD_OBJ_TAG)
LEAN_COVERAGE_FALLBACK := $(LEAN_COVERAGE_TEST).fallback
$(LEAN_COVERAGE_TEST): tests/lean/verified_decision_coverage.c $(LEAN_TCALC_PREBUILT) | $(LEAN_TCALC_OBJ_DIR)
	$(CC) -std=c11 -O2 -Wall -Wextra -Werror -I$(TCALC_REF_DIR) $^ -o $@
$(LEAN_COVERAGE_FALLBACK): tests/lean/verified_decision_coverage.c \
		$(addprefix $(TCALC_REF_BUILD_DIR)/,tcalc_ref.o tcalc_x86_core.o tcalc_x86_ext.o) | $(LEAN_TCALC_OBJ_DIR)
	$(CC) -std=c11 -O2 -Wall -Wextra -Werror -I$(TCALC_REF_DIR) $^ -o $@
.PHONY: test-native-lean-coverage
test-native-lean-host: test-native-lean-coverage
test-native-lean-coverage: $(LEAN_COVERAGE_TEST) $(LEAN_COVERAGE_FALLBACK)
	$(LEAN_COVERAGE_TEST)
	$(LEAN_COVERAGE_FALLBACK)
endif

.PHONY: regen-lean-module check-lean-package
# A missing generated plan can be regenerated by the comparison build's
# ordinary module reader before the compiled checker itself can link.
LEAN_REGEN_READER = $(if $(wildcard $(LEAN_COMPILED_SOURCE)),$(BIN),$(LEAN_TCALC_OBJ_DIR)/module-reader.$(BUILD_OBJ_TAG))
LEAN_REGEN_COMPILED = $(if $(wildcard $(LEAN_COMPILED_SOURCE)),$(LEAN_COMPILED),0)
regen-lean-module: $(RULEC_BIN)
	$(MAKE) LEAN_COMPILED=$(LEAN_REGEN_COMPILED) BIN=$(LEAN_REGEN_READER) $(LEAN_REGEN_READER)
	python3 tools/rulec/regen_lean_module.py $(abspath $(LEAN_REGEN_READER)) $(RULEC_BIN) \
		$(LEAN_RULES_SRC_DIR)/LeanKernel.module $(TCALC_REF_DIR)/TcalcCatalogue.module $(LEAN_COMPILED_SOURCE)

check-lean-package:
	python3 tools/rulec/check_lean_package.py $(TCALC_REF_DIR)

test-native-lean-host: check-lean-package

.PHONY: bench-lean-repros
bench-lean-repros:
	$(MAKE) LEAN_COMPILED=1 BIN=$(LEAN_TCALC_OBJ_DIR)/bench-cetta.$(BUILD_OBJ_TAG) $(LEAN_TCALC_OBJ_DIR)/bench-cetta.$(BUILD_OBJ_TAG)
	python3 benchmarks/lean/run.py --cetta $(LEAN_TCALC_OBJ_DIR)/bench-cetta.$(BUILD_OBJ_TAG) $(LEAN_BENCH_ARGS)

.PHONY: bench-lean-compile
bench-lean-compile: $(BIN) $(RULEC_BIN)
	python3 benchmarks/lean/compile.py --cetta $(abspath $(BIN)) --rulec $(abspath $(RULEC_BIN)) --cc "$(CC)"

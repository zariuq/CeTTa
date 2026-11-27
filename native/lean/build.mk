# Lean 4 kernel hosted as pure tcalc rules (`cetta --lang lean` and `lib_lean`).
#
# Zero Lean runtime, zero checker semantics in C beside tcalc:
#   - Compiles the shared NDJSON structural decoder, rule loader, generic fast
#     tcalc VM, WAM rule dispatcher, and session wrapper from $(TCALC_REF_DIR)/lean_rules/.
#   - Links the reference host and the two HOL-checked first-order objects.
#     The comparison profiles also link the separate higher-order, query,
#     and equation objects.

TCALC_REF_DIR ?= ../../tcalc/reference
TCALC_REF_BUILD_DIR ?= $(TCALC_REF_DIR)/build
LEAN_RULES_SRC_DIR := $(TCALC_REF_DIR)/lean_rules
LEAN_TCALC_OBJ_DIR := runtime/lean

LEAN_SHARED_NAMES := lean_rules_format lean_ndjson_facts tcalc_wam_dispatch tcalc_fast_vm lean_tcalc_session
LEAN_SHARED_OBJS := $(addprefix $(LEAN_TCALC_OBJ_DIR)/,$(addsuffix .$(BUILD_OBJ_TAG).o,$(LEAN_SHARED_NAMES)))
LEAN_TCALC_PREBUILT := $(addprefix $(TCALC_REF_BUILD_DIR)/,tcalc_ref.o tcalc_engine.o)
ifeq ($(shell uname -m),x86_64)
LEAN_TCALC_PREBUILT += $(addprefix $(TCALC_REF_BUILD_DIR)/tcalc_x86_,core.o ext.o ho.o queries.o eq.o)
endif

LEAN_TCALC_INCLUDES := -I$(TCALC_REF_DIR) -I$(LEAN_RULES_SRC_DIR) \
	-DCETTA_LEAN_RULES_REL_PATH=\"$(LEAN_RULES_SRC_DIR)/lean_kernel.tcalc\"

SRC += native/lean/lean_cli.c native/lean/lean_cetta_module.c
LEAN_COMPILED ?= 0
LEAN_SHARED_ARCHIVE := $(LEAN_TCALC_OBJ_DIR)/liblean_tcalc.$(BUILD_OBJ_TAG)$(if $(filter 1,$(LEAN_COMPILED)),.compiled).a
LDFLAGS += $(LEAN_SHARED_ARCHIVE) $(LEAN_TCALC_PREBUILT)
BRIDGE_DEPS += $(LEAN_SHARED_ARCHIVE)

LEAN_COMPILED_SOURCE ?= $(LEAN_TCALC_OBJ_DIR)/lean_kernel_program.c
ifeq ($(LEAN_COMPILED),1)
SRC += native/lean/lean_compiled.c
LEAN_COMPILED_PROGRAM := $(LEAN_TCALC_OBJ_DIR)/lean_kernel_program.$(BUILD_OBJ_TAG).o
LEAN_CATALOGUE_SCHEMA ?= ../../Mettapedia/metta/gslt/module/TcalcCatalogue.module
# A previously built CeTTa with the module reader provides the bootstrap.
LEAN_MODULE_READER ?= ./cetta

$(LEAN_TCALC_OBJ_DIR)/lean_kernel_program.c: $(LEAN_RULES_SRC_DIR)/LeanKernel.module \
		$(LEAN_RULES_SRC_DIR)/lean_kernel.tcalc $(LEAN_CATALOGUE_SCHEMA) \
		tools/rulec/regen_lean_module.py tools/rulec/dump_wire.metta \
		$(wildcard tools/rulec/compiler/*.[ch]) | $(LEAN_TCALC_OBJ_DIR)
	$(MAKE) $(RULEC_BIN)
	python3 tools/rulec/regen_lean_module.py $(LEAN_MODULE_READER) $(RULEC_BIN) $< $(LEAN_CATALOGUE_SCHEMA) $@

$(LEAN_COMPILED_PROGRAM): $(LEAN_COMPILED_SOURCE) native/tcalc/tcalc_compiled.h | $(LEAN_TCALC_OBJ_DIR)
	$(CC) -std=c11 -O0 -Wall -Wextra -Werror -Inative/tcalc -c $< -o $@
endif

native/lean/%.o: CFLAGS += $(LEAN_TCALC_INCLUDES)
native/lean/lean_cli.$(BUILD_OBJ_TAG).stage0.o \
native/lean/lean_cli.$(BUILD_OBJ_TAG).o \
native/lean/lean_cli.$(BUILD_OBJ_TAG).runtime-stats.o: | $(LEAN_SHARED_ARCHIVE)

$(LEAN_TCALC_OBJ_DIR):
	@mkdir -p $@

$(TCALC_REF_BUILD_DIR)/tcalc_ref.o: $(TCALC_REF_DIR)/tcalc_ref.c \
		$(TCALC_REF_DIR)/tcalc_ref.h $(TCALC_REF_DIR)/tcalc_ref_internal.h \
		$(wildcard $(TCALC_REF_DIR)/x86/*_abi.h)
	$(MAKE) -C $(TCALC_REF_DIR) BUILD=$(abspath $(TCALC_REF_BUILD_DIR)) $(abspath $@)

$(TCALC_REF_BUILD_DIR)/tcalc_engine.o: $(TCALC_REF_DIR)/tcalc_engine.c \
		$(TCALC_REF_DIR)/tcalc_engine.h $(TCALC_REF_DIR)/tcalc_ref.h $(TCALC_REF_DIR)/tcalc_ref_internal.h
	$(MAKE) -C $(TCALC_REF_DIR) BUILD=$(abspath $(TCALC_REF_BUILD_DIR)) $(abspath $@)

$(TCALC_REF_BUILD_DIR)/tcalc_x86_%.o: $(TCALC_REF_DIR)/x86/tcalc_x86_%.S
	$(MAKE) -C $(TCALC_REF_DIR) BUILD=$(abspath $(TCALC_REF_BUILD_DIR)) $(abspath $@)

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
	ar rcs $@ $(LEAN_SHARED_OBJS) $(LEAN_COMPILED_PROGRAM)

.PHONY: test-native-lean-host
test-native-lean-host: $(BIN) tests/lean/test_lean_host.py
	python3 tests/lean/test_lean_host.py $(abspath $(BIN)) $(if $(filter 1,$(LEAN_COMPILED)),--compiled)

ifeq ($(LEAN_COMPILED),1)
.PHONY: test-native-lean-module
test-native-lean-host: test-native-lean-module
test-native-lean-module: $(BIN) tests/lean/test_lean_module.py $(LEAN_RULES_SRC_DIR)/LeanKernel.module
	$(MAKE) $(RULEC_BIN)
	python3 tests/lean/test_lean_module.py $(abspath $(BIN)) $(RULEC_BIN) $(LEAN_RULES_SRC_DIR)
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

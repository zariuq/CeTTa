MM0K_GEN = native/mm0_module/generated
MM0K_RULEC_OUTPUTS = $(addprefix $(MM0K_GEN)/,mm0k_module.c mm0k_module_ids.h MM0Kernel.dag census.txt)
$(MM0K_RULEC_OUTPUTS) &: $(MM0K_GEN)/MM0Kernel.wire native/mm0_module/mm0k.bindings native/mm0/build.mk $(RULEC_TRACKED_DEPS) | $(RULEC_BIN) $(RULEC_VALIDATE_BIN)
	$(call rulec_tracked_module,$(MM0K_GEN),MM0Kernel,mm0k_module.c,mm0k_module_ids.h,--functional --cache-constants --bindings native/mm0_module/mm0k.bindings)
$(MM0K_GEN)/mm0k_instance_names.h: $(MM0K_RULEC_OUTPUTS) native/mm0/mm0_kernel_instance.c native/mm0_module/mm0k.exports \
		native/mm0/mm0_compiled_kernel.c native/mm0/mm0_host_views.inc native/rule_module/rc_kernel_instance.inc $(wildcard native/mm0/*.h) $(RULEC_INSTANCE_DEPS)
	$(call rulec_instance_names,native/mm0/mm0_kernel_instance.c,mmk_,$(shell cat native/mm0_module/mm0k.exports))
$(foreach variant,o stage0.o runtime-stats.o,native/mm0/mm0_kernel_instance.$(BUILD_OBJ_TAG).$(variant)): $(MM0K_GEN)/mm0k_instance_names.h $(MM0K_RULEC_OUTPUTS)

MM0S_GEN = native/mm0_spec_module/generated
MM0S_RULEC_OUTPUTS = $(addprefix $(MM0S_GEN)/,mm0s_module.c mm0s_module_ids.h MM0Spec.dag census.txt)
$(MM0S_RULEC_OUTPUTS) &: $(MM0S_GEN)/MM0Spec.wire native/mm0_spec_module/mm0s.bindings native/mm0/build.mk $(RULEC_TRACKED_DEPS) | $(RULEC_BIN) $(RULEC_VALIDATE_BIN)
	$(call rulec_tracked_module,$(MM0S_GEN),MM0Spec,mm0s_module.c,mm0s_module_ids.h,--functional --cache-constants --compact --bindings native/mm0_spec_module/mm0s.bindings)
$(MM0S_GEN)/mm0s_instance_names.h: $(MM0S_RULEC_OUTPUTS) native/mm0/mm0_spec_instance.c native/mm0_spec_module/mm0s.exports \
		native/mm0/mm0_spec_compiled.c $(wildcard native/mm0/*.h) $(RULEC_INSTANCE_DEPS)
	$(call rulec_instance_names,native/mm0/mm0_spec_instance.c,mms_,$(shell cat native/mm0_spec_module/mm0s.exports))
$(foreach variant,o stage0.o runtime-stats.o,native/mm0/mm0_spec_instance.$(BUILD_OBJ_TAG).$(variant)): $(MM0S_GEN)/mm0s_instance_names.h $(MM0S_RULEC_OUTPUTS)

NATIVE_MM0_CORE_SRC = $(addprefix native/mm0/,mm0_base.c mm0_holes.c mm0_mmb.c mm0_spec.c mm0_semantic.c)
NATIVE_MM0_COMPILED_SRC = native/mm0/mm0_kernel_instance.c native/mm0/mm0_spec_instance.c native/mmb_reader_module/mrm_instance.c native/rule_module/rc_hole_ledger.c
SRC += $(NATIVE_MM0_CORE_SRC) native/mm0/mm0_kernel_instance.c native/mm0/mm0_spec_instance.c native/mm0/mm0_cetta_module.c
SRC += native/mm0/mm0_writer.c

NATIVE_MM0_TEST_DIR ?= runtime/native-mm0
NATIVE_MM0_TEST_CFLAGS ?= -O2 -g -std=c11 -Wall -Wextra -Wpedantic -Werror
NATIVE_MM0_INST_CFLAGS ?= -O2 -g -std=c11 -pthread -Wall -Wextra -Werror -ffunction-sections -fdata-sections -I. -Inative/mm0
NATIVE_MM0_SPEC_INST_CFLAGS ?= -Os -g -std=c11 -pthread -Wall -Wextra -Werror -ffunction-sections -fdata-sections -I. -Inative/mm0
NATIVE_MM0_SANITIZE_CFLAGS ?= -O1 -g -std=c11 -Wall -Wextra -Wpedantic -Werror \
	-fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer
NATIVE_MM0_INST_SANITIZE_CFLAGS ?= -O1 -g -std=c11 -pthread -Wall -Wextra -Werror -I. -Inative/mm0 \
	-fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer
NATIVE_MM0_HEADERS = $(wildcard native/mm0/*.h) native/mm0/mm0_program.inc native/mm0/mm0_host_views.inc native/mm0/mm0_compiled_kernel.c \
	native/mm0/mm0_spec_compiled.c \
	native/mm0_module/generated/mm0k_module.c native/mm0_module/generated/mm0k_module_ids.h \
	native/mm0_module/generated/mm0k_instance_names.h \
	native/mm0_spec_module/generated/mm0s_module.c native/mm0_spec_module/generated/mm0s_module_ids.h \
	native/mm0_spec_module/generated/mm0s_instance_names.h \
	native/mmb_reader_module/generated/mmb_reader.c native/mmb_reader_module/generated/mmb_reader_ids.h \
	native/mmb_reader_module/generated/mmb_reader_instance_names.h \
	native/rule_module/rc_hole_ledger.h native/rule_module/rc_kernel_mode.h native/rule_module/rc_kernel_host.h \
	native/rule_module/rc_kernel_host.c native/rule_module/rc_kernel_instance.inc native/rule_runtime/rc_rt.c \
	$(wildcard native/rule_components/*.h native/rule_components/*.c) $(CHECKED_DEPS)
NATIVE_MM0_FIXTURES ?= tests/mm0/fixtures

NATIVE_MM0_INST_OBJS = $(NATIVE_MM0_TEST_DIR)/mm0_kernel_instance.o $(NATIVE_MM0_TEST_DIR)/mm0_spec_instance.o $(NATIVE_MM0_TEST_DIR)/mrm_instance.o $(NATIVE_MM0_TEST_DIR)/rc_hole_ledger.o
NATIVE_MM0_INST_SAN_OBJS = $(NATIVE_MM0_TEST_DIR)/mm0_kernel_instance_san.o $(NATIVE_MM0_TEST_DIR)/mm0_spec_instance_san.o $(NATIVE_MM0_TEST_DIR)/mrm_instance_san.o $(NATIVE_MM0_TEST_DIR)/rc_hole_ledger_san.o
NATIVE_MM0_INST_CHK_OBJS = $(NATIVE_MM0_TEST_DIR)/mm0_kernel_instance_chk.o $(NATIVE_MM0_TEST_DIR)/mm0_spec_instance_chk.o $(NATIVE_MM0_TEST_DIR)/mrm_instance_chk.o $(NATIVE_MM0_TEST_DIR)/rc_hole_ledger.o

$(NATIVE_MM0_TEST_DIR):
	mkdir -p $@

$(NATIVE_MM0_TEST_DIR)/mm0_kernel_instance.o: native/mm0/mm0_kernel_instance.c $(NATIVE_MM0_HEADERS) | $(NATIVE_MM0_TEST_DIR)
	$(CC) $(NATIVE_MM0_INST_CFLAGS) -c $< -o $@

$(NATIVE_MM0_TEST_DIR)/mm0_spec_instance.o: native/mm0/mm0_spec_instance.c $(NATIVE_MM0_HEADERS) | $(NATIVE_MM0_TEST_DIR)
	$(CC) $(NATIVE_MM0_SPEC_INST_CFLAGS) -c $< -o $@

$(NATIVE_MM0_TEST_DIR)/mrm_instance.o: native/mmb_reader_module/mrm_instance.c $(NATIVE_MM0_HEADERS) | $(NATIVE_MM0_TEST_DIR)
	$(CC) $(NATIVE_MM0_INST_CFLAGS) -c $< -o $@

$(NATIVE_MM0_TEST_DIR)/rc_hole_ledger.o: native/rule_module/rc_hole_ledger.c native/rule_module/rc_hole_ledger.h | $(NATIVE_MM0_TEST_DIR)
	$(CC) $(NATIVE_MM0_INST_CFLAGS) -c $< -o $@

$(NATIVE_MM0_TEST_DIR)/mm0_kernel_instance_san.o: native/mm0/mm0_kernel_instance.c $(NATIVE_MM0_HEADERS) | $(NATIVE_MM0_TEST_DIR)
	$(CC) $(NATIVE_MM0_INST_SANITIZE_CFLAGS) -c $< -o $@

$(NATIVE_MM0_TEST_DIR)/mm0_spec_instance_san.o: native/mm0/mm0_spec_instance.c $(NATIVE_MM0_HEADERS) | $(NATIVE_MM0_TEST_DIR)
	$(CC) $(NATIVE_MM0_INST_SANITIZE_CFLAGS) -c $< -o $@

$(NATIVE_MM0_TEST_DIR)/mrm_instance_san.o: native/mmb_reader_module/mrm_instance.c $(NATIVE_MM0_HEADERS) | $(NATIVE_MM0_TEST_DIR)
	$(CC) $(NATIVE_MM0_INST_SANITIZE_CFLAGS) -c $< -o $@

$(NATIVE_MM0_TEST_DIR)/rc_hole_ledger_san.o: native/rule_module/rc_hole_ledger.c native/rule_module/rc_hole_ledger.h | $(NATIVE_MM0_TEST_DIR)
	$(CC) $(NATIVE_MM0_INST_SANITIZE_CFLAGS) -c $< -o $@

$(NATIVE_MM0_TEST_DIR)/mm0_kernel_instance_chk.o: native/mm0/mm0_kernel_instance.c $(NATIVE_MM0_HEADERS) | $(NATIVE_MM0_TEST_DIR)
	$(CC) $(NATIVE_MM0_INST_CFLAGS) -DRC_CHECK_NATIVE -c $< -o $@

$(NATIVE_MM0_TEST_DIR)/mm0_spec_instance_chk.o: native/mm0/mm0_spec_instance.c $(NATIVE_MM0_HEADERS) | $(NATIVE_MM0_TEST_DIR)
	$(CC) $(NATIVE_MM0_INST_CFLAGS) -DRC_CHECK_NATIVE -c $< -o $@

$(NATIVE_MM0_TEST_DIR)/mrm_instance_chk.o: native/mmb_reader_module/mrm_instance.c $(NATIVE_MM0_HEADERS) | $(NATIVE_MM0_TEST_DIR)
	$(CC) $(NATIVE_MM0_INST_CFLAGS) -DRC_CHECK_NATIVE -c $< -o $@

$(NATIVE_MM0_TEST_DIR)/mm0_check: tests/mm0/mm0_check.c $(NATIVE_MM0_CORE_SRC) $(NATIVE_MM0_INST_OBJS) $(NATIVE_MM0_HEADERS) | $(NATIVE_MM0_TEST_DIR)
	$(CC) $(NATIVE_MM0_TEST_CFLAGS) -pthread -Wl,--gc-sections -I. -Inative/mm0 $< $(NATIVE_MM0_CORE_SRC) $(CHECKED_SRC) $(NATIVE_MM0_INST_OBJS) -o $@

$(NATIVE_MM0_TEST_DIR)/mm0_check_checknative: tests/mm0/mm0_check.c $(NATIVE_MM0_CORE_SRC) $(NATIVE_MM0_INST_CHK_OBJS) $(NATIVE_MM0_HEADERS) | $(NATIVE_MM0_TEST_DIR)
	$(CC) $(NATIVE_MM0_TEST_CFLAGS) -pthread -Wl,--gc-sections -I. -Inative/mm0 $< $(NATIVE_MM0_CORE_SRC) $(CHECKED_SRC) $(NATIVE_MM0_INST_CHK_OBJS) -o $@

$(NATIVE_MM0_TEST_DIR)/test_mm0: tests/mm0/test_mm0.c $(NATIVE_MM0_CORE_SRC) $(NATIVE_MM0_INST_OBJS) $(NATIVE_MM0_HEADERS) | $(NATIVE_MM0_TEST_DIR)
	$(CC) $(NATIVE_MM0_TEST_CFLAGS) -pthread -Wl,--gc-sections -I. -Inative/mm0 $< $(NATIVE_MM0_CORE_SRC) $(CHECKED_SRC) $(NATIVE_MM0_INST_OBJS) -o $@

$(NATIVE_MM0_TEST_DIR)/test_mm0_sanitized: tests/mm0/test_mm0.c $(NATIVE_MM0_CORE_SRC) $(NATIVE_MM0_INST_SAN_OBJS) $(NATIVE_MM0_HEADERS) | $(NATIVE_MM0_TEST_DIR)
	$(CC) $(NATIVE_MM0_SANITIZE_CFLAGS) -pthread -I. -Inative/mm0 $< $(NATIVE_MM0_CORE_SRC) $(CHECKED_SRC) $(NATIVE_MM0_INST_SAN_OBJS) -o $@

$(NATIVE_MM0_TEST_DIR)/mm0_check_sanitized: tests/mm0/mm0_check.c $(NATIVE_MM0_CORE_SRC) $(NATIVE_MM0_INST_SAN_OBJS) $(NATIVE_MM0_HEADERS) | $(NATIVE_MM0_TEST_DIR)
	$(CC) $(NATIVE_MM0_SANITIZE_CFLAGS) -pthread -I. -Inative/mm0 $< $(NATIVE_MM0_CORE_SRC) $(CHECKED_SRC) $(NATIVE_MM0_INST_SAN_OBJS) -o $@

# The repaired boundaries: ownership of conversions and expressions, step
# charging of every row and witness, atomic admission under exhaustion.
$(NATIVE_MM0_TEST_DIR)/test_boundary: tests/mm0/test_boundary.c $(NATIVE_MM0_CORE_SRC) $(NATIVE_MM0_INST_OBJS) $(NATIVE_MM0_HEADERS) | $(NATIVE_MM0_TEST_DIR)
	$(CC) $(NATIVE_MM0_TEST_CFLAGS) -pthread -I. -Inative/mm0 $< $(NATIVE_MM0_CORE_SRC) $(CHECKED_SRC) $(NATIVE_MM0_INST_OBJS) -o $@

$(NATIVE_MM0_TEST_DIR)/test_boundary_sanitized: tests/mm0/test_boundary.c $(NATIVE_MM0_CORE_SRC) $(NATIVE_MM0_INST_SAN_OBJS) $(NATIVE_MM0_HEADERS) | $(NATIVE_MM0_TEST_DIR)
	$(CC) $(NATIVE_MM0_SANITIZE_CFLAGS) -pthread -I. -Inative/mm0 $< $(NATIVE_MM0_CORE_SRC) $(CHECKED_SRC) $(NATIVE_MM0_INST_SAN_OBJS) -o $@

$(NATIVE_MM0_TEST_DIR)/test_mm0_holes: tests/mm0/test_mm0_holes.c $(NATIVE_MM0_CORE_SRC) $(NATIVE_MM0_INST_OBJS) $(NATIVE_MM0_HEADERS) | $(NATIVE_MM0_TEST_DIR)
	$(CC) $(NATIVE_MM0_TEST_CFLAGS) -pthread -I. -Inative/mm0 $< $(NATIVE_MM0_CORE_SRC) $(CHECKED_SRC) $(NATIVE_MM0_INST_OBJS) -o $@

$(NATIVE_MM0_TEST_DIR)/test_mm0_holes_sanitized: tests/mm0/test_mm0_holes.c $(NATIVE_MM0_CORE_SRC) $(NATIVE_MM0_INST_SAN_OBJS) $(NATIVE_MM0_HEADERS) | $(NATIVE_MM0_TEST_DIR)
	$(CC) $(NATIVE_MM0_SANITIZE_CFLAGS) -pthread -I. -Inative/mm0 $< $(NATIVE_MM0_CORE_SRC) $(CHECKED_SRC) $(NATIVE_MM0_INST_SAN_OBJS) -o $@

$(addprefix $(NATIVE_MM0_TEST_DIR)/,test_mm0_holes test_mm0_holes_sanitized test_alloc_failure): tests/mm0/mmb_file.h

.PHONY: test-native-mm0-holes
test-native-mm0-holes: $(NATIVE_MM0_TEST_DIR)/test_mm0_holes $(NATIVE_MM0_TEST_DIR)/test_mm0_holes_sanitized
	$(NATIVE_MM0_TEST_DIR)/test_mm0_holes
	$(NATIVE_MM0_TEST_DIR)/test_mm0_holes_sanitized

# Helpers of tests/mm0/bench.py: a small launcher measuring one process, and
# an allocation counter for LD_PRELOAD (glibc).
$(NATIVE_MM0_TEST_DIR)/measure: tests/mm0/measure.c | $(NATIVE_MM0_TEST_DIR)
	$(CC) -O2 -std=c11 -Wall -Wextra $< -o $@

$(NATIVE_MM0_TEST_DIR)/alloc_count.so: tests/mm0/alloc_count.c | $(NATIVE_MM0_TEST_DIR)
	$(CC) -O2 -shared -fPIC $< -o $@

.PHONY: native-mm0-bench-tools
native-mm0-bench-tools: $(NATIVE_MM0_TEST_DIR)/mm0_check $(NATIVE_MM0_TEST_DIR)/measure $(NATIVE_MM0_TEST_DIR)/alloc_count.so

# Every allocation of the core can be made to fail (tests/mm0/test_alloc_failure.c).
$(NATIVE_MM0_TEST_DIR)/test_alloc_failure: tests/mm0/test_alloc_failure.c $(NATIVE_MM0_CORE_SRC) $(NATIVE_MM0_INST_SAN_OBJS) $(NATIVE_MM0_HEADERS) | $(NATIVE_MM0_TEST_DIR)
	$(CC) $(NATIVE_MM0_SANITIZE_CFLAGS) -pthread -I. -Inative/mm0 $< $(NATIVE_MM0_CORE_SRC) $(CHECKED_SRC) $(NATIVE_MM0_INST_SAN_OBJS) \
		-Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc -o $@

# The core alone: corpus loading, the semantic route, admission, and the
# MMB and specification controls (tests/mm0/test_mmb.py).
.PHONY: test-native-mm0-core test-native-mm0-sanitized test-native-mm0-alloc test-native-mm0-host \
	test-native-mm0-mutation
test-native-mm0-core: $(NATIVE_MM0_TEST_DIR)/test_mm0 $(NATIVE_MM0_TEST_DIR)/mm0_check \
		$(NATIVE_MM0_TEST_DIR)/test_boundary
	$(NATIVE_MM0_TEST_DIR)/test_mm0 $(NATIVE_MM0_FIXTURES)/hol.mmb $(NATIVE_MM0_FIXTURES)/hol.mm0
	$(NATIVE_MM0_TEST_DIR)/test_boundary
	python3 tests/mm0/test_mmb.py $(NATIVE_MM0_TEST_DIR)/mm0_check
	python3 tests/mm0/test_dummy_identity.py $(NATIVE_MM0_TEST_DIR)/mm0_check

test-native-mm0-sanitized: $(NATIVE_MM0_TEST_DIR)/test_mm0_sanitized $(NATIVE_MM0_TEST_DIR)/mm0_check_sanitized \
		$(NATIVE_MM0_TEST_DIR)/test_boundary_sanitized
	$(NATIVE_MM0_TEST_DIR)/test_mm0_sanitized $(NATIVE_MM0_FIXTURES)/hol.mmb $(NATIVE_MM0_FIXTURES)/hol.mm0
	$(NATIVE_MM0_TEST_DIR)/test_boundary_sanitized
	python3 tests/mm0/test_mmb.py $(NATIVE_MM0_TEST_DIR)/mm0_check_sanitized
	python3 tests/mm0/test_dummy_identity.py $(NATIVE_MM0_TEST_DIR)/mm0_check_sanitized

# Allocation failure at every allocation of loads and of proofs given as data.
test-native-mm0-alloc: $(NATIVE_MM0_TEST_DIR)/test_alloc_failure
	$(NATIVE_MM0_TEST_DIR)/test_alloc_failure $(NATIVE_MM0_FIXTURES)/hol.mmb $(NATIVE_MM0_FIXTURES)/hol.mm0 \
		$(NATIVE_MM0_FIXTURES)/peano.mmb $(NATIVE_MM0_FIXTURES)/peano.mm0 1

# MM0 through CeTTa's public languages: import, stored proofs, handles.
test-prime-suite: test-native-mm0-host
test-native-mm0-host: $(BIN) tests/mm0/test_host.py
	python3 tests/mm0/test_host.py $(abspath $(BIN))

# Reuse the qualified runtime objects; only the adapter enables fault hooks.
NATIVE_MM0_FAULT_BIN ?= runtime/cetta-mm0-faults-$(BUILD_OBJ_TAG)
NATIVE_MM0_ADAPTER_OBJ = native/mm0/mm0_cetta_module.$(BUILD_OBJ_TAG)$(if $(filter 1,$(ENABLE_RUNTIME_STATS)),.runtime-stats,).o
NATIVE_MM0_FAULT_OBJ = runtime/bootstrap/mm0_module_fault.$(BUILD_OBJ_TAG)$(if $(filter 1,$(ENABLE_RUNTIME_STATS)),.runtime-stats,).o
MM0_HOST_HEADERS = src/record_index.h src/u64_index.h src/gslt_u32_index_v1.h src/seal.h
$(NATIVE_MM0_FAULT_OBJ): native/mm0/mm0_cetta_module.c $(NATIVE_MM0_HEADERS) $(MM0_HOST_HEADERS) $(BUILD_CONFIG_HEADER)
	@mkdir -p $(dir $@)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DMM0_ADAPTER_FAULTS -c $< -o $@

$(NATIVE_MM0_FAULT_BIN): $(filter-out $(NATIVE_MM0_ADAPTER_OBJ),$(OBJ)) $(NATIVE_MM0_FAULT_OBJ) $(BRIDGE_DEPS)
	$(link_cetta_binary)

.PHONY: test-native-mm0-publication
test-native-mm0-publication: $(NATIVE_MM0_FAULT_BIN)
	python3 tests/mm0/test_publication.py $(abspath $(NATIVE_MM0_FAULT_BIN))

# Qualification, not part of `make test` (minutes): each check of the
# verifier is weakened in turn and the tests above must notice.  Add
# NATIVE_MM0_MUTATION_FLAGS=--host to rebuild CeTTa for the module mutants.
test-native-mm0-mutation:
	python3 tests/mm0/mutation.py $(NATIVE_MM0_MUTATION_FLAGS)

SUITE_CORRECTNESS_GATES += test-native-mm0-core test-native-mm0-host

NATIVE_MM0_BRIDGE_SRC = $(NATIVE_MM0_CORE_SRC) native/mm0/mm0_cetta_module.c \
	src/seal.c src/native_handle.c src/shared_transition.c src/u64_index.c src/gslt_u32_index_v1.c \
	src/atom.c $(SYMBOL_STANDALONE_SRC) src/binding/frame_identity.c $(CHECKED_SRC)
NATIVE_MM0_BRIDGE_BIN = runtime/test_mm0_bridge-$(BUILD_OBJ_TAG)
$(NATIVE_MM0_BRIDGE_BIN) $(NATIVE_MM0_BRIDGE_BIN)-sanitized: $(MM0_HOST_HEADERS)
$(NATIVE_MM0_BRIDGE_BIN): tests/mm0/test_bridge.c $(NATIVE_MM0_BRIDGE_SRC) $(NATIVE_MM0_INST_OBJS) $(NATIVE_MM0_HEADERS) $(BUILD_CONFIG_HEADER)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DMM0_ADAPTER_FAULTS -DCETTA_TEST_HOOKS -Inative/mm0 \
		-ffunction-sections -fdata-sections -Wl,--gc-sections \
		-o $@ $< $(NATIVE_MM0_BRIDGE_SRC) $(NATIVE_MM0_INST_OBJS) $(LDFLAGS)

.PHONY: test-native-mm0-bridge
test-native-mm0-bridge: $(NATIVE_MM0_BRIDGE_BIN)
	$(NATIVE_MM0_BRIDGE_BIN)
SUITE_CORRECTNESS_GATES += test-native-mm0-bridge

$(NATIVE_MM0_BRIDGE_BIN)-sanitized: tests/mm0/test_bridge.c $(NATIVE_MM0_BRIDGE_SRC) $(NATIVE_MM0_INST_SAN_OBJS) $(NATIVE_MM0_HEADERS) $(BUILD_CONFIG_HEADER)
	$(CC) $(CPPFLAGS) $(CFLAGS) -O1 -g -DMM0_ADAPTER_FAULTS -DCETTA_TEST_HOOKS -Inative/mm0 \
		-ffunction-sections -fdata-sections -Wl,--gc-sections \
		-fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer \
		-o $@ $< $(NATIVE_MM0_BRIDGE_SRC) $(NATIVE_MM0_INST_SAN_OBJS) $(LDFLAGS)

.PHONY: test-native-mm0-bridge-sanitized
test-native-mm0-bridge-sanitized: $(NATIVE_MM0_BRIDGE_BIN)-sanitized
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 $(NATIVE_MM0_BRIDGE_BIN)-sanitized

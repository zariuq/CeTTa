HOL_COMPILED_KERNEL_NAMES = runtime/generated/hol_light/kernel_v1_names.h
HOL_COMPILED_KERNEL_SRC = native/hol_light/hol_kernel_instance.c
HOL_COMPILED_KERNEL_API = hol_ck_new hol_ck_free hol_ck_for_kernel \
	hol_ck_mk_type_in hol_ck_type_subst hol_ck_tyvars_exact \
	hol_ck_mk_const_in hol_ck_mk_const_at hol_ck_tm_comb hol_ck_tm_abs hol_ck_type_of \
	hol_ck_alphaorder hol_ck_vfree_in hol_ck_freesin hol_ck_frees_exact \
	hol_ck_type_vars_in_term_exact hol_ck_variant hol_ck_vsubst hol_ck_inst \
	hol_ck_REFL hol_ck_TRANS hol_ck_MK_COMB hol_ck_ABS hol_ck_BETA hol_ck_ASSUME \
	hol_ck_EQ_MP hol_ck_DEDUCT_ANTISYM_RULE hol_ck_INST_TYPE hol_ck_INST \
	hol_ck_check_new_type hol_ck_check_new_constant hol_ck_check_new_axiom \
	hol_ck_check_new_definition hol_ck_check_new_type_definition \
	hol_ck_finish_new_type_definition hol_ck_decl_standard \
	hol_ck_stats hol_ck_stats_for_kernel hol_ck_stats_reset hol_ck_set_timing hol_ck_dump_profile
HOL_COMPILED_KERNEL_DEPS = $(HOL_COMPILED_KERNEL_NAMES) \
	native/hol_light/hol_compiled_kernel.c native/hol_light/hol_compiled_kernel.h \
	native/hol_light/hol_host_views.inc \
	native/hol_light_module/generated/hol_module.c native/hol_light_module/generated/hol_module_ids.h \
	native/rule_module/rc_kernel_mode.h native/rule_module/rc_kernel_host.h \
	native/rule_module/rc_kernel_host.c native/rule_module/rc_kernel_instance.inc \
	native/rule_runtime/rc_rt.h native/rule_runtime/rc_rt.c \
	$(wildcard native/rule_components/*.h native/rule_components/*.c) $(CHECKED_DEPS)

HOL_LIGHT_CORE_SRC = $(addprefix native/hol_light/,hol_core.c hol_env.c hol_gc.c hol_api.c hol_print.c hol_export.c hol_stream.c hol_qdag.c) \
	$(HOL_COMPILED_KERNEL_SRC)
SRC += $(HOL_LIGHT_CORE_SRC) native/hol_light/hol_cetta_module.c native/hol_light/hol_tcalc_graph.c native/hol_light/hol_graph_store.c native/hol_light/hol_physical.c native/kernel/proof_worker.c native/hol_light/hol_cli.c

.PRECIOUS: $(HOL_COMPILED_KERNEL_NAMES)

$(HOL_COMPILED_KERNEL_NAMES): native/hol_light/hol_kernel_instance.c tools/rulec/instance_names.sh native/hol_light/build.mk \
		$(filter-out $(HOL_COMPILED_KERNEL_NAMES),$(HOL_COMPILED_KERNEL_DEPS))
	@mkdir -p $(dir $@)
	@set -eu; \
	work=$$(mktemp -d "$(dir $@).kernel.XXXXXX"); \
	trap 'rm -rf -- "$$work"' EXIT; \
	mkdir -p "$$work/$(dir $@)"; \
	sh tools/rulec/instance_names.sh native/hol_light/hol_kernel_instance.c "$$work/$@" hlck_ "$(HOL_COMPILED_KERNEL_API)" \
		-O0 -std=c11 -D_POSIX_C_SOURCE=200809L -DRC_COUNT -pthread -I"$$work" -I. -Inative/hol_light >/dev/null; \
	mv -- "$$work/$@" "$@"

$(foreach variant,o stage0.o runtime-stats.o,native/hol_light/hol_kernel_instance.$(BUILD_OBJ_TAG).$(variant)): \
		$(HOL_COMPILED_KERNEL_DEPS)

HOL_LIGHT_TEST_DIR ?= runtime/hol-light
HOL_LIGHT_TEST_CFLAGS ?= -O2 -g -std=c11 -Wall -Wextra -Wpedantic -Werror
HOL_LIGHT_HEADERS = $(wildcard native/hol_light/*.h native/mam/*.h) native/hol_light/hol_std_data.inc \
                    native/hol_light/hol_program.inc src/proof_program.h $(HOL_COMPILED_KERNEL_DEPS)
HOL_LIGHT_TEST_BINS = $(addprefix $(HOL_LIGHT_TEST_DIR)/,test_kernel test_stream test_boundaries test_qdag)

$(HOL_LIGHT_TEST_DIR):
	mkdir -p $@

$(HOL_LIGHT_TEST_DIR)/%: tests/hol_light/%.c tests/hol_light/test_util.h $(HOL_LIGHT_CORE_SRC) $(HOL_LIGHT_HEADERS) | $(HOL_LIGHT_TEST_DIR)
	$(CC) $(HOL_LIGHT_TEST_CFLAGS) -D_POSIX_C_SOURCE=200809L -I. -Inative/hol_light $< $(HOL_LIGHT_CORE_SRC) $(CHECKED_SRC) -lpthread -o $@

.PHONY: test-hol-light-kernel test-hol-light-host
test-hol-light-kernel: $(HOL_LIGHT_TEST_BINS)
	$(HOL_LIGHT_TEST_DIR)/test_kernel
	$(HOL_LIGHT_TEST_DIR)/test_stream
	$(HOL_LIGHT_TEST_DIR)/test_boundaries
	$(HOL_LIGHT_TEST_DIR)/test_qdag

test-prime-suite: test-hol-light-host
test-hol-light-host: $(BIN) tests/hol_light/test_host.py
	python3 tests/hol_light/test_host.py $(abspath $(BIN))

.PHONY: test-hol-tcalc-graph
test-hol-tcalc-graph: $(BIN) tests/hol_light/test_tcalc_graph.py
	python3 tests/hol_light/test_tcalc_graph.py --cetta "$(BIN)" --worker "$(or $(TCALC_HOL_BIN),hol_tcalc)" $(if $(filter 0,$(ENABLE_LANG_PRIME)),--language petta --language he)

test-hol-light-host: test-hol-tcalc-graph

HOL_LIGHT_BRIDGE_TEST_BIN = runtime/test_hol_bridge-$(BUILD_OBJ_TAG)
$(HOL_LIGHT_BRIDGE_TEST_BIN) $(HOL_LIGHT_BRIDGE_TEST_BIN)-sanitized: src/record_index.h src/u64_index.h src/gslt_u32_index_v1.h
HOL_LIGHT_BRIDGE_SRC = native/hol_light/hol_cetta_module.c native/hol_light/hol_tcalc_graph.c native/hol_light/hol_graph_store.c native/hol_light/hol_physical.c native/kernel/proof_worker.c native/hol_light/hol_cli.c \
	$(TCALC_CORE_SRC) src/seal.c src/native_handle.c src/u64_index.c src/gslt_u32_index_v1.c src/atom.c $(SYMBOL_STANDALONE_SRC) src/binding/frame_identity.c $(CHECKED_SRC)
$(HOL_LIGHT_BRIDGE_TEST_BIN): tests/hol_light/test_bridge.c tests/hol_light/test_util.h $(HOL_LIGHT_CORE_SRC) $(HOL_LIGHT_BRIDGE_SRC) $(HOL_LIGHT_HEADERS) $(BUILD_CONFIG_HEADER) $(TCALC_LINK)
	@mkdir -p runtime
	$(CC) $(CPPFLAGS) $(CFLAGS) -DCETTA_TEST_HOOKS -I. -Inative/hol_light -I$(TCALC_REF_DIR) -ffunction-sections -fdata-sections -Wl,--gc-sections,--wrap=hol_EQ_MP \
		-o $@ $< $(HOL_LIGHT_CORE_SRC) $(HOL_LIGHT_BRIDGE_SRC) $(TCALC_LINK) $(STANDALONE_LDFLAGS)

.PHONY: test-hol-light-bridge
test-hol-light-bridge: $(HOL_LIGHT_BRIDGE_TEST_BIN)
	$(HOL_LIGHT_BRIDGE_TEST_BIN)

$(HOL_LIGHT_BRIDGE_TEST_BIN)-sanitized: tests/hol_light/test_bridge.c tests/hol_light/test_util.h $(HOL_LIGHT_CORE_SRC) $(HOL_LIGHT_BRIDGE_SRC) $(HOL_LIGHT_HEADERS) $(BUILD_CONFIG_HEADER) $(TCALC_LINK)
	$(CC) $(CPPFLAGS) $(CFLAGS) -O1 -g -DCETTA_TEST_HOOKS -I. -Inative/hol_light -I$(TCALC_REF_DIR) \
		-ffunction-sections -fdata-sections -Wl,--gc-sections,--wrap=hol_EQ_MP \
		-fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer \
		-o $@ $< $(HOL_LIGHT_CORE_SRC) $(HOL_LIGHT_BRIDGE_SRC) $(TCALC_LINK) $(STANDALONE_LDFLAGS)

.PHONY: test-hol-light-bridge-sanitized
test-hol-light-bridge-sanitized: $(HOL_LIGHT_BRIDGE_TEST_BIN)-sanitized
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 $(HOL_LIGHT_BRIDGE_TEST_BIN)-sanitized

SUITE_CORRECTNESS_GATES += test-hol-light-kernel test-hol-light-host test-hol-light-bridge

$(HOL_LIGHT_TEST_DIR)/bench_kernel: benchmarks/hol_light/bench_kernel.c $(HOL_LIGHT_CORE_SRC) $(HOL_LIGHT_HEADERS) | $(HOL_LIGHT_TEST_DIR)
	$(CC) $(HOL_LIGHT_TEST_CFLAGS) -D_POSIX_C_SOURCE=200809L -I. -Inative/hol_light $< $(HOL_LIGHT_CORE_SRC) $(CHECKED_SRC) -lpthread -o $@

$(HOL_LIGHT_TEST_DIR)/gen_streams: benchmarks/hol_light/gen_streams.c $(HOL_LIGHT_CORE_SRC) $(HOL_LIGHT_HEADERS) | $(HOL_LIGHT_TEST_DIR)
	$(CC) $(HOL_LIGHT_TEST_CFLAGS) -D_POSIX_C_SOURCE=200809L -I. -Inative/hol_light $< $(HOL_LIGHT_CORE_SRC) $(CHECKED_SRC) -lpthread -o $@

.PHONY: bench-hol-light
bench-hol-light: $(HOL_LIGHT_TEST_DIR)/bench_kernel
	$(HOL_LIGHT_TEST_DIR)/bench_kernel

$(HOL_LIGHT_TEST_DIR)/bench_lifetimes: benchmarks/hol_light/bench_lifetimes.c $(HOL_LIGHT_CORE_SRC) $(HOL_LIGHT_HEADERS) | $(HOL_LIGHT_TEST_DIR)
	$(CC) $(HOL_LIGHT_TEST_CFLAGS) -D_POSIX_C_SOURCE=200809L -I. -Inative/hol_light $< $(HOL_LIGHT_CORE_SRC) $(CHECKED_SRC) -lpthread -o $@

.PHONY: bench-hol-light-lifetimes
bench-hol-light-lifetimes: $(HOL_LIGHT_TEST_DIR)/bench_lifetimes
	$(HOL_LIGHT_TEST_DIR)/bench_lifetimes check 1000000
	$(HOL_LIGHT_TEST_DIR)/bench_lifetimes record 1000000

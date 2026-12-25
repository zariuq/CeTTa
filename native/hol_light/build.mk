HOL_LIGHT_CORE_SRC = $(addprefix native/hol_light/,hol_core.c hol_env.c hol_gc.c hol_api.c hol_print.c hol_export.c hol_stream.c hol_qdag.c)
SRC += $(HOL_LIGHT_CORE_SRC) native/hol_light/hol_cetta_module.c native/hol_light/hol_tcalc_graph.c native/hol_light/hol_graph_store.c native/hol_light/hol_physical.c native/kernel/proof_worker.c native/hol_light/hol_cli.c

HOL_LIGHT_TEST_DIR ?= runtime/hol-light
HOL_LIGHT_TEST_CFLAGS ?= -O2 -g -std=c11 -Wall -Wextra -Wpedantic -Werror
HOL_LIGHT_HEADERS = $(wildcard native/hol_light/*.h native/mam/*.h) native/hol_light/hol_std_data.inc
HOL_LIGHT_TEST_BINS = $(addprefix $(HOL_LIGHT_TEST_DIR)/,test_kernel test_stream test_boundaries test_qdag)

$(HOL_LIGHT_TEST_DIR):
	mkdir -p $@

$(HOL_LIGHT_TEST_DIR)/%: tests/hol_light/%.c tests/hol_light/test_util.h $(HOL_LIGHT_CORE_SRC) $(HOL_LIGHT_HEADERS) | $(HOL_LIGHT_TEST_DIR)
	$(CC) $(HOL_LIGHT_TEST_CFLAGS) -D_POSIX_C_SOURCE=200809L -I. -Inative/hol_light $< $(HOL_LIGHT_CORE_SRC) -lpthread -o $@

.PHONY: test-hol-light-kernel test-hol-light-host
test-hol-light-kernel: $(HOL_LIGHT_TEST_BINS)
	$(HOL_LIGHT_TEST_DIR)/test_kernel
	$(HOL_LIGHT_TEST_DIR)/test_stream
	$(HOL_LIGHT_TEST_DIR)/test_boundaries
	$(HOL_LIGHT_TEST_DIR)/test_qdag

test-prime-suite: test-hol-light-host
test-hol-light-host: $(BIN) tests/hol_light/test_host.py
	python3 tests/hol_light/test_host.py $(abspath $(BIN))

# Each operation of generated streams, decided by a second kernel written in Python as well.
.PHONY: test-hol-light-probes
test-hol-light-probes: $(BIN) $(HOL_LIGHT_TEST_DIR)/fuzz_gen tests/hol_light/check_probes.py
	python3 tests/hol_light/check_probes.py "$(abspath $(BIN))" $(HOL_LIGHT_TEST_DIR)/fuzz_gen

test-hol-light-host: test-hol-light-probes

.PHONY: test-hol-tcalc-graph
test-hol-tcalc-graph: $(BIN) tests/hol_light/test_tcalc_graph.py
	python3 tests/hol_light/test_tcalc_graph.py --cetta "$(BIN)" --worker "$(or $(TCALC_HOL_BIN),hol_tcalc)" $(if $(filter 0,$(ENABLE_LANG_PRIME)),--language petta --language he)

test-hol-light-host: test-hol-tcalc-graph

HOL_LIGHT_BRIDGE_TEST_BIN = runtime/test_hol_bridge-$(BUILD_OBJ_TAG)
$(HOL_LIGHT_BRIDGE_TEST_BIN) $(HOL_LIGHT_BRIDGE_TEST_BIN)-sanitized: src/record_index.h src/u64_index.h src/gslt_u32_index_v1.h
HOL_LIGHT_BRIDGE_SRC = native/hol_light/hol_cetta_module.c native/hol_light/hol_tcalc_graph.c native/hol_light/hol_graph_store.c native/hol_light/hol_physical.c native/kernel/proof_worker.c native/hol_light/hol_cli.c \
	$(TCALC_CORE_SRC) src/seal.c src/native_handle.c src/shared_transition.c src/u64_index.c src/gslt_u32_index_v1.c src/atom.c $(SYMBOL_STANDALONE_SRC) src/binding/frame_identity.c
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
	$(CC) $(HOL_LIGHT_TEST_CFLAGS) -D_POSIX_C_SOURCE=200809L -I. -Inative/hol_light $< $(HOL_LIGHT_CORE_SRC) -lpthread -o $@

$(HOL_LIGHT_TEST_DIR)/gen_streams: benchmarks/hol_light/gen_streams.c $(HOL_LIGHT_CORE_SRC) $(HOL_LIGHT_HEADERS) | $(HOL_LIGHT_TEST_DIR)
	$(CC) $(HOL_LIGHT_TEST_CFLAGS) -D_POSIX_C_SOURCE=200809L -I. -Inative/hol_light $< $(HOL_LIGHT_CORE_SRC) -lpthread -o $@

.PHONY: bench-hol-light
bench-hol-light: $(HOL_LIGHT_TEST_DIR)/bench_kernel
	$(HOL_LIGHT_TEST_DIR)/bench_kernel

$(HOL_LIGHT_TEST_DIR)/bench_lifetimes: benchmarks/hol_light/bench_lifetimes.c $(HOL_LIGHT_CORE_SRC) $(HOL_LIGHT_HEADERS) | $(HOL_LIGHT_TEST_DIR)
	$(CC) $(HOL_LIGHT_TEST_CFLAGS) -D_POSIX_C_SOURCE=200809L -I. -Inative/hol_light $< $(HOL_LIGHT_CORE_SRC) -lpthread -o $@

.PHONY: bench-hol-light-lifetimes
bench-hol-light-lifetimes: $(HOL_LIGHT_TEST_DIR)/bench_lifetimes
	$(HOL_LIGHT_TEST_DIR)/bench_lifetimes check 1000000
	$(HOL_LIGHT_TEST_DIR)/bench_lifetimes record 1000000

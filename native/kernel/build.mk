# Shared scoped matching and rewrite components, built from the t-ISA and
# matching sources in native/tcalc; a normal build does not consult another
# checkout.
KERNEL_TISA = native/tcalc/tisa
TISA_BUILD := runtime/tisa-build
TISA_LIBRARY := runtime/libtisa.a
TISA_TOOL := runtime/tisa
TISA_RUNNER := runtime/tisarun
TISA_CC = $(CESTA_NATIVE_CC)
TISA_CPPFLAGS :=
TISA_CFLAGS = -O2 -std=c11 -Wall -Wextra $(WERROR_FLAG)
include $(KERNEL_TISA)/build.mk

.PHONY: tisa tisarun test-tisa-client test-tisa-cesta test-tisa-images test-tisa-programs
tisa: $(TISA_LIBRARY) $(TISA_TOOL)
tisarun: $(TISA_RUNNER)
test-tisa-client: $(TISA_BUILD)/test-client
	$<

# Run the MeTTa authors, their independent answer checks and mutation controls
# against the reference interpreter and the compiler from the same checkout.
test-tisa-programs: $(BIN) $(TISA_TOOL) $(TISA_RUNNER) $(KERNEL_TISA)/text/tisa.metta
	@set -eu; \
		d=$$(mktemp -d "$(TISA_BUILD)/cases.XXXXXX"); \
		trap 'rm -rf -- "$$d"' EXIT; \
		for program in unify emit; do \
			python3 -B native/tcalc/matching/test_$$program.py --work "$$d/$$program" \
				--cetta "$(abspath $(BIN))" --tisarun "$(abspath $(TISA_RUNNER))"; \
			cmp "$(KERNEL_MATCHING)/native_$$program.hol" "$$d/$$program/native_$$program.hol"; \
			python3 -B $(KERNEL_MATCHING)/export.py --out "$$d/match" --component "$$program" \
				--cetta "$(abspath $(BIN))" --tisa "$(abspath $(TISA_TOOL))"; \
			cmp "$(KERNEL_MATCHING)/native_$$program.S" "$$d/match/native_$$program.S"; \
		done; \
		cmp $(KERNEL_MATCHING)/emit_layout.generated.h "$$d/match/emit_layout.generated.h"; \
		for program in pair observe word constructor tcunify tcbuild; do \
			python3 -B native/kernel/export_pair.py --out "$$d/kernel" --component "$$program" \
				--cetta "$(abspath $(BIN))" --tisarun "$(abspath $(TISA_TOOL))"; \
		done; \
		for file in "$$d/kernel/"*.{S,hol,generated.h} "$$d/kernel/"*_prog.txt; do \
			cmp "native/kernel/$${file##*/}" "$$file"; \
		done; \
		echo 'PASS: MeTTa authors reproduce the eight native components and layouts'

# Compare the entire exported records, including occurrence paths and receipts.
TISA_IMAGE_SOURCES = $(wildcard native/kernel/native_*_prog.txt native/tcalc/matching/native_*_prog.txt)
test-tisa-images: $(TISA_TOOL) $(TISA_IMAGE_SOURCES)
	@set -eu; \
		image=$$(mktemp "$(TISA_BUILD)/record.XXXXXX"); trap 'rm -f "$$image"' EXIT; \
		cp native/kernel/native_pair_prog.txt "$$image"; \
		if $(TISA_TOOL) --image "$$image" pair "$(TISA_BUILD)/./$${image##*/}" 2>/dev/null; then \
			echo 'FAIL: image output aliases its source'; exit 1; \
		fi; \
		cmp native/kernel/native_pair_prog.txt "$$image"; \
		for program in $(TISA_IMAGE_SOURCES); do \
			stem=$${program%_prog.txt}; \
			$(TISA_TOOL) --image "$$image" "$${stem##*/}" "$$program"; \
			cmp "$$stem.hol" "$$image"; \
		done; \
		echo 'PASS: $(words $(TISA_IMAGE_SOURCES)) native image records reproduced'

# The checked Cesta caller and the MeTTa definitions meet at the leaf ABI.
# Keep both language tools out of the standalone t-ISA build.
test-tisa-cesta: $(BIN) $(CESTA) $(TISA_TOOL) $(TISA_LIBRARY) tests/tisa/lengths.metta \
		tests/tisa/lengths.cesta tests/tisa/test_cesta.c $(KERNEL_TISA)/text/tisa.metta
	@set -eu; \
		d=$$(mktemp -d "$(TISA_BUILD)/lengths.XXXXXX"); \
		trap 'rm -f "$$d"/{lengths.c,lengths.h,word.hol,narrow.hol,client}; rmdir "$$d"' EXIT; \
		$(CESTA) checked header tests/tisa/lengths.cesta -o "$$d/lengths.h"; \
		$(CESTA) export-c tests/tisa/lengths.cesta -o "$$d/lengths.c"; \
		$(TISA_CC) $(TISA_CFLAGS) $(TISA_INCLUDES) -I"$$d" -UNDEBUG tests/tisa/test_cesta.c \
			"$$d/lengths.c" $(TISA_LIBRARY) -o "$$d/client"; \
		./$(BIN) --lang petta --no-results tests/tisa/lengths.metta "$$d/word.hol" "$$d/narrow.hol"; \
		$(TISA_TOOL) --check "$$d/word.hol"; \
		"$$d/client" "$$d/word.hol" "$$d/narrow.hol"

KERNEL_MATCHING = native/tcalc/matching
KERNEL_BUILD = runtime/native-kernel-$(BUILD_OBJ_TAG)$(if $(filter 1,$(ENABLE_SANITIZERS)),-sanitized,)
KERNEL_LIBRARY = $(KERNEL_BUILD)/libnative_match.a
KERNEL_COMPONENT_OBJ = $(KERNEL_BUILD)/native_components.o
KERNEL_WORD_IMAGE = $(KERNEL_BUILD)/native_word_image.o
KERNEL_CONSTRUCTOR_IMAGE = $(KERNEL_BUILD)/native_constructor_image.o
KERNEL_BATCH_IMAGE = $(KERNEL_BUILD)/native_batch_image.o
KERNEL_OBSERVE_IMAGE = $(KERNEL_BUILD)/native_observe_image.o
KERNEL_PAIR_IMAGE = $(KERNEL_BUILD)/native_pair_image.o
KERNEL_TCUNIFY_IMAGE = $(KERNEL_BUILD)/native_tcunify_image.o
KERNEL_TCBUILD_IMAGE = $(KERNEL_BUILD)/native_tcbuild_image.o
KERNEL_TCALC_IMAGES = $(KERNEL_TCUNIFY_IMAGE) $(KERNEL_TCBUILD_IMAGE)
KERNEL_INPUTS = $(TISA_HEADERS) $(TISA_SOURCES) $(TISA_DIR)build.mk $(shell find $(KERNEL_MATCHING) -type f)
KERNEL_CFLAGS = -O2 -std=c11 -Wall -Wextra $(WERROR_FLAG)
KERNEL_PRIVATE_INCLUDES = -I$(KERNEL_TISA)/text -I$(KERNEL_TISA)

# The clients include the host core to see its solver. Link the rest of
# the host's test objects once, leaving the matcher independently buildable.
HOST_MATCHING ?= $(abspath $(KERNEL_MATCHING))
HOST_MATCHING_BUILD ?= $(abspath $(KERNEL_BUILD))/reference-checks
HOST_MATCHING_CFLAGS ?= $(KERNEL_CFLAGS)
.PHONY: test-tcalc-matching
test-tcalc-matching: $(filter-out %/tcalc_core.export.o,$(call tcalc_small,plain))
	$(MAKE) -C "$(HOST_MATCHING)" DEVELOPMENT_REFERENCE=1 BUILD="$(HOST_MATCHING_BUILD)" \
		"$(HOST_MATCHING_BUILD)/libnative_match.a"
	@set -eu; for test in test_tcalc_view test_emit_tcalc; do \
		$(CC) $(HOST_MATCHING_CFLAGS) -UNDEBUG -D_POSIX_C_SOURCE=200809L -DTISA_DEV_REFERENCE=1 \
			$(TCALC_TEST_INCLUDES) $(KERNEL_PRIVATE_INCLUDES) -I"$(HOST_MATCHING)" \
			"$(HOST_MATCHING)/$$test.c" "$(HOST_MATCHING)/native_tcalc_view.c" \
			"$(HOST_MATCHING_BUILD)/libnative_match.a" $^ -pthread -o "$(HOST_MATCHING_BUILD)/$$test"; \
		(cd "$(HOST_MATCHING)" && "$(HOST_MATCHING_BUILD)/$$test"); \
	done

native/kernel/pair.%.o native/kernel/observe.%.o native/kernel/constructor.%.o native/kernel/tcalc_native.%.o: private CFLAGS += $(KERNEL_PRIVATE_INCLUDES)
ifeq ($(ENABLE_SANITIZERS),1)
KERNEL_CFLAGS = -O1 -g -std=c11 -Wall -Wextra $(WERROR_FLAG) -fsanitize=$(SANITIZERS) -fno-omit-frame-pointer
endif
# A configuration whose objects are linked into shared libraries compiles the
# components as it compiles its own objects, so their thread-local storage
# takes a model valid in a shared object.  The executable's configuration
# keeps its own model.
ifeq ($(ENABLE_PIC),1)
KERNEL_CFLAGS += -fPIC
endif
SRC += native/kernel/kernel.c native/kernel/batch.c native/kernel/constructor.c native/kernel/pair.c native/kernel/observe.c native/kernel/reference.c native/kernel/tcalc_native.c
OBJ += $(KERNEL_COMPONENT_OBJ) $(KERNEL_TCALC_IMAGES) $(KERNEL_PAIR_IMAGE) $(KERNEL_WORD_IMAGE) $(KERNEL_OBSERVE_IMAGE) $(KERNEL_CONSTRUCTOR_IMAGE)
OBJ += $(KERNEL_BATCH_IMAGE)

# The package's own makefile rebuilds an object when its sources change, not
# when its flags do, so the flags are recorded beside the objects and a change
# of either rebuilds the library from scratch.  Whether a warning stops the
# build does not change an object, and tests differ from "all" in just that.
KERNEL_FLAGS_RECORD = $(KERNEL_BUILD)/flags
$(KERNEL_FLAGS_RECORD): FORCE | $(KERNEL_BUILD)
	@set -eu; tmp_flags=$$(mktemp "$(KERNEL_BUILD)/.flags.XXXXXX"); \
	trap 'rm -f "$$tmp_flags"' EXIT INT TERM; \
	printf '%s\n' '$(CESTA_NATIVE_CC)' '$(filter-out $(WERROR_FLAG),$(KERNEL_CFLAGS))' > "$$tmp_flags"; \
	if ! cmp -s "$$tmp_flags" "$@"; then mv "$$tmp_flags" "$@"; fi

$(KERNEL_LIBRARY): $(KERNEL_INPUTS) $(KERNEL_FLAGS_RECORD)
	@python3 tools/check_native_kernel_components.py native/kernel/IMAGES.json
	@$(MAKE) -B -s -C $(KERNEL_MATCHING) CC="$(CESTA_NATIVE_CC)" \
		CFLAGS="$(KERNEL_CFLAGS)" DEVELOPMENT_REFERENCE=0 BUILD="$(abspath $(KERNEL_BUILD))" "$(abspath $@)"

$(KERNEL_COMPONENT_OBJ): $(KERNEL_LIBRARY)
	$(CESTA_NATIVE_CC) -r -nostdlib -Wl,--whole-archive $< -Wl,--no-whole-archive -o $@

$(KERNEL_TCUNIFY_IMAGE): native/kernel/native_tcunify.S | $(KERNEL_BUILD)
	$(CESTA_NATIVE_CC) -c $< -o $@
$(KERNEL_TCBUILD_IMAGE): native/kernel/native_tcbuild.S | $(KERNEL_BUILD)
	$(CESTA_NATIVE_CC) -c $< -o $@
$(KERNEL_PAIR_IMAGE): native/kernel/native_pair.S | $(KERNEL_BUILD)
	$(CESTA_NATIVE_CC) -c $< -o $@
$(KERNEL_OBSERVE_IMAGE): native/kernel/native_observe.S | $(KERNEL_BUILD)
	$(CESTA_NATIVE_CC) -c $< -o $@
$(KERNEL_CONSTRUCTOR_IMAGE): native/kernel/native_constructor.S | $(KERNEL_BUILD)
	$(CESTA_NATIVE_CC) -c $< -o $@
$(KERNEL_WORD_IMAGE): native/kernel/native_word.S | $(KERNEL_BUILD)
	$(CESTA_NATIVE_CC) -c $< -o $@
$(KERNEL_BATCH_IMAGE): native/kernel/native_batch.S native/kernel/batch.h native/kernel/native_batch_expected.inc | $(KERNEL_BUILD)
	$(CESTA_NATIVE_CC) -c $< -o $@
$(KERNEL_BUILD):
	mkdir -p $@

.PHONY: check-native-kernel-components test-native-kernel-session
check-native-kernel-components:
	@python3 tools/check_native_kernel_components.py native/kernel/IMAGES.json

$(KERNEL_BUILD)/test_session: tests/test_native_kernel_session.c native/kernel/kernel.c native/kernel/batch.c native/kernel/constructor.c native/kernel/kernel.h native/kernel/pair.c native/kernel/observe.c native/kernel/reference.c $(KERNEL_PAIR_IMAGE) $(KERNEL_WORD_IMAGE) $(KERNEL_OBSERVE_IMAGE) $(KERNEL_CONSTRUCTOR_IMAGE) $(KERNEL_BATCH_IMAGE) $(KERNEL_LIBRARY)
	$(CC) $(CPPFLAGS) $(KERNEL_CFLAGS) $(KERNEL_PRIVATE_INCLUDES) -UNDEBUG native/kernel/kernel.c native/kernel/batch.c native/kernel/constructor.c native/kernel/pair.c native/kernel/observe.c native/kernel/reference.c $< $(KERNEL_PAIR_IMAGE) $(KERNEL_WORD_IMAGE) $(KERNEL_OBSERVE_IMAGE) $(KERNEL_CONSTRUCTOR_IMAGE) $(KERNEL_BATCH_IMAGE) $(KERNEL_LIBRARY) -pthread -o $@
test-native-kernel-session: $(KERNEL_BUILD)/test_session
	@$<

$(KERNEL_BUILD)/test_decide: tests/tcalc/tcalc_kernel_decide_test.c tests/tcalc/tcalc_decide_test.c $(TCALC_CORE_SRC) $(TCALC_UNIT) $(TCALC_LINK) native/kernel/kernel.c native/kernel/batch.c native/kernel/constructor.c native/kernel/pair.c native/kernel/observe.c native/kernel/reference.c native/kernel/tcalc_bridge.h native/kernel/tcalc_native.c $(KERNEL_TCALC_IMAGES) $(KERNEL_PAIR_IMAGE) $(KERNEL_WORD_IMAGE) $(KERNEL_OBSERVE_IMAGE) $(KERNEL_CONSTRUCTOR_IMAGE) $(KERNEL_BATCH_IMAGE) $(KERNEL_LIBRARY)
	$(CC) $(CPPFLAGS) $(KERNEL_CFLAGS) $(KERNEL_PRIVATE_INCLUDES) -UNDEBUG -D_POSIX_C_SOURCE=200809L -Inative/tcalc \
		tests/tcalc/tcalc_kernel_decide_test.c $(TCALC_TEST_INCLUDES) $(TCALC_CORE_SRC) native/tcalc/tcalc_syntax.c $(TCALC_LINK) \
		native/kernel/kernel.c native/kernel/batch.c native/kernel/constructor.c native/kernel/pair.c native/kernel/observe.c native/kernel/reference.c native/kernel/tcalc_native.c $(KERNEL_TCALC_IMAGES) $(KERNEL_PAIR_IMAGE) $(KERNEL_WORD_IMAGE) $(KERNEL_OBSERVE_IMAGE) $(KERNEL_CONSTRUCTOR_IMAGE) $(KERNEL_BATCH_IMAGE) $(KERNEL_LIBRARY) -pthread -o $@
.PHONY: test-native-kernel-decide
test-native-kernel-decide: $(KERNEL_BUILD)/test_decide
	@set -e; for mode in c x86 hybrid; do "$<" "$$mode"; done

$(KERNEL_BUILD)/test_tcalc_unify: tests/tcalc/tcalc_native_unify_test.c $(TCALC_CORE_SRC) $(TCALC_UNIT) $(TCALC_LINK) native/kernel/kernel.c native/kernel/batch.c native/kernel/constructor.c native/kernel/pair.c native/kernel/observe.c native/kernel/reference.c native/kernel/tcalc_bridge.h native/kernel/tcalc_native.c $(KERNEL_TCALC_IMAGES) $(KERNEL_PAIR_IMAGE) $(KERNEL_WORD_IMAGE) $(KERNEL_OBSERVE_IMAGE) $(KERNEL_CONSTRUCTOR_IMAGE) $(KERNEL_BATCH_IMAGE) $(KERNEL_LIBRARY)
	$(CC) $(CPPFLAGS) $(KERNEL_CFLAGS) $(KERNEL_PRIVATE_INCLUDES) -UNDEBUG -D_POSIX_C_SOURCE=200809L -Inative/tcalc \
		tests/tcalc/tcalc_native_unify_test.c $(TCALC_TEST_INCLUDES) $(filter-out $(TCALC_CORE),$(TCALC_CORE_SRC)) native/tcalc/tcalc_syntax.c $(TCALC_LINK) \
		native/kernel/kernel.c native/kernel/batch.c native/kernel/constructor.c native/kernel/pair.c native/kernel/observe.c native/kernel/reference.c native/kernel/tcalc_native.c $(KERNEL_TCALC_IMAGES) $(KERNEL_PAIR_IMAGE) $(KERNEL_WORD_IMAGE) $(KERNEL_OBSERVE_IMAGE) $(KERNEL_CONSTRUCTOR_IMAGE) $(KERNEL_BATCH_IMAGE) $(KERNEL_LIBRARY) -pthread -o $@
.PHONY: test-native-tcalc-unify
test-native-tcalc-unify: $(KERNEL_BUILD)/test_tcalc_unify
	@"$<" 20000 1 && "$<" 20000 2

$(KERNEL_BUILD)/test_resident_failures: tests/tcalc/tcalc_kernel_decide_test.c tests/tcalc/tcalc_decide_test.c $(TCALC_CORE_SRC) $(TCALC_UNIT) $(TCALC_LINK) native/kernel/kernel.c native/kernel/batch.c native/kernel/constructor.c native/kernel/pair.c native/kernel/observe.c native/kernel/reference.c native/kernel/tcalc_bridge.h native/kernel/tcalc_native.c $(KERNEL_TCALC_IMAGES) $(KERNEL_PAIR_IMAGE) $(KERNEL_WORD_IMAGE) $(KERNEL_OBSERVE_IMAGE) $(KERNEL_CONSTRUCTOR_IMAGE) $(KERNEL_BATCH_IMAGE) $(KERNEL_LIBRARY)
	$(CC) $(CPPFLAGS) $(KERNEL_CFLAGS) $(KERNEL_PRIVATE_INCLUDES) -UNDEBUG -D_POSIX_C_SOURCE=200809L -DCETTA_BATCH_ALLOCATION_TEST=1 -Inative/tcalc \
		tests/tcalc/tcalc_kernel_decide_test.c $(TCALC_TEST_INCLUDES) $(TCALC_CORE_SRC) native/tcalc/tcalc_syntax.c $(TCALC_LINK) \
		native/kernel/kernel.c native/kernel/batch.c native/kernel/constructor.c native/kernel/pair.c native/kernel/observe.c native/kernel/reference.c native/kernel/tcalc_native.c $(KERNEL_TCALC_IMAGES) $(KERNEL_PAIR_IMAGE) $(KERNEL_WORD_IMAGE) $(KERNEL_OBSERVE_IMAGE) $(KERNEL_CONSTRUCTOR_IMAGE) $(KERNEL_BATCH_IMAGE) $(KERNEL_LIBRARY) -pthread -Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc -o $@
.PHONY: test-native-kernel-resident-failures
test-native-kernel-resident-failures: $(KERNEL_BUILD)/test_resident_failures
	@set -e; for mode in c x86 hybrid; do "$<" "$$mode"; done

$(KERNEL_BUILD)/test_pair: tests/test_native_kernel_pair.c native/kernel/pair.c native/kernel/pair.h $(KERNEL_PAIR_IMAGE) $(KERNEL_WORD_IMAGE) $(KERNEL_OBSERVE_IMAGE) $(KERNEL_CONSTRUCTOR_IMAGE) $(KERNEL_BATCH_IMAGE) $(KERNEL_LIBRARY)
	$(CC) $(CPPFLAGS) $(KERNEL_CFLAGS) $(KERNEL_PRIVATE_INCLUDES) -UNDEBUG native/kernel/pair.c native/kernel/observe.c $< $(KERNEL_PAIR_IMAGE) $(KERNEL_WORD_IMAGE) $(KERNEL_OBSERVE_IMAGE) $(KERNEL_CONSTRUCTOR_IMAGE) $(KERNEL_BATCH_IMAGE) $(KERNEL_LIBRARY) -pthread -o $@
.PHONY: test-native-kernel-pair
test-native-kernel-pair: $(KERNEL_BUILD)/test_pair
	@$<

KERNEL_MATCH_SUITES = frames patterns numeric lookup
KERNEL_MATCH_TESTS = $(addprefix $(KERNEL_BUILD)/test_match_,$(KERNEL_MATCH_SUITES))
KERNEL_MATCH_SRC = src/symbol.c src/scalar_trie.c src/atom.c src/binding/frame_identity.c src/match.c src/binding/closure.c src/binding/frame_schema.c src/binding/slot_store.c src/binding/activation_view.c src/prime_need.c src/petta_semantics.c src/term_graph.c src/term_canon.c src/variant_shape.c src/variant_instance.c src/term_universe.c src/shared_transition.c src/native_cost.c src/weight_ledger.c
$(KERNEL_BUILD)/test_match_%: tests/kernel_match_%.c tests/native_kernel_matching_runner.h $(wildcard tests/test_match*.c tests/test_pattern_bindings.c tests/test_bindings_lookup_index.c) $(KERNEL_MATCH_SRC) native/kernel/kernel.c native/kernel/batch.c native/kernel/constructor.c native/kernel/pair.c native/kernel/observe.c native/kernel/reference.c $(KERNEL_PAIR_IMAGE) $(KERNEL_WORD_IMAGE) $(KERNEL_OBSERVE_IMAGE) $(KERNEL_CONSTRUCTOR_IMAGE) $(KERNEL_BATCH_IMAGE) $(KERNEL_LIBRARY) $(BUILD_CONFIG_HEADER)
	$(CC) $(CPPFLAGS) -DCETTA_TEST_HOOKS=1 -DCETTA_RUNTIME_STATS_IMPL=1 $(CFLAGS) $(KERNEL_PRIVATE_INCLUDES) -UNDEBUG -ffunction-sections -fdata-sections -Wl,--gc-sections -o $@ $< $(KERNEL_MATCH_SRC) native/kernel/kernel.c native/kernel/batch.c native/kernel/constructor.c native/kernel/pair.c native/kernel/observe.c native/kernel/reference.c $(KERNEL_PAIR_IMAGE) $(KERNEL_WORD_IMAGE) $(KERNEL_OBSERVE_IMAGE) $(KERNEL_CONSTRUCTOR_IMAGE) $(KERNEL_BATCH_IMAGE) $(KERNEL_LIBRARY) $(STANDALONE_LDFLAGS) -pthread
# The lookup suite refuses chosen allocations through its own malloc.
$(KERNEL_BUILD)/test_match_lookup: LDFLAGS += -Wl,--wrap=malloc
.PHONY: test-native-kernel-matching
test-native-kernel-matching: $(KERNEL_MATCH_TESTS)
	@set -e; for test in $(KERNEL_MATCH_TESTS); do for mode in c x86 hybrid; do "$$test" "$$mode"; done; done

$(KERNEL_BUILD)/test_observe: tests/test_native_kernel_observe.c native/kernel/observe.c native/kernel/observe.h $(KERNEL_OBSERVE_IMAGE) $(KERNEL_CONSTRUCTOR_IMAGE) $(KERNEL_BATCH_IMAGE) $(KERNEL_LIBRARY)
	$(CC) $(CPPFLAGS) $(KERNEL_CFLAGS) $(KERNEL_PRIVATE_INCLUDES) -UNDEBUG native/kernel/observe.c $< $(KERNEL_OBSERVE_IMAGE) $(KERNEL_CONSTRUCTOR_IMAGE) $(KERNEL_BATCH_IMAGE) $(KERNEL_LIBRARY) -pthread -o $@
.PHONY: test-native-kernel-observe
test-native-kernel-observe: $(KERNEL_BUILD)/test_observe
	@$<

$(KERNEL_BUILD)/test_reference: tests/test_native_kernel_reference.c native/kernel/kernel.c native/kernel/batch.c native/kernel/constructor.c native/kernel/reference.c native/kernel/reference.h native/kernel/kernel.h native/kernel/pair.c native/kernel/observe.c $(KERNEL_PAIR_IMAGE) $(KERNEL_WORD_IMAGE) $(KERNEL_OBSERVE_IMAGE) $(KERNEL_CONSTRUCTOR_IMAGE) $(KERNEL_BATCH_IMAGE) $(KERNEL_LIBRARY)
	$(CC) $(CPPFLAGS) $(KERNEL_CFLAGS) $(KERNEL_PRIVATE_INCLUDES) -UNDEBUG native/kernel/kernel.c native/kernel/batch.c native/kernel/constructor.c native/kernel/reference.c native/kernel/pair.c native/kernel/observe.c $< $(KERNEL_PAIR_IMAGE) $(KERNEL_WORD_IMAGE) $(KERNEL_OBSERVE_IMAGE) $(KERNEL_CONSTRUCTOR_IMAGE) $(KERNEL_BATCH_IMAGE) $(KERNEL_LIBRARY) -pthread -o $@
.PHONY: test-native-kernel-reference
test-native-kernel-reference: $(KERNEL_BUILD)/test_reference
	@$<

$(KERNEL_PAIR_IMAGE) $(KERNEL_WORD_IMAGE) $(KERNEL_OBSERVE_IMAGE) $(KERNEL_CONSTRUCTOR_IMAGE): | check-native-kernel-components

$(KERNEL_BUILD)/test_transform_errors: tests/test_kernel_transform_errors.c src/transform_core.c $(CHECKED_SRC) $(KERNEL_MATCH_SRC) $(BUILD_CONFIG_HEADER)
	$(CC) $(CPPFLAGS) -DCETTA_TEST_HOOKS=1 -DCETTA_RUNTIME_STATS_IMPL=1 $(CFLAGS) -UNDEBUG -ffunction-sections -fdata-sections -Wl,--gc-sections -o $@ $< src/transform_core.c $(CHECKED_SRC) $(KERNEL_MATCH_SRC) $(STANDALONE_LDFLAGS)
.PHONY: test-kernel-transform-errors
test-kernel-transform-errors: $(KERNEL_BUILD)/test_transform_errors
	@$<

$(KERNEL_BUILD)/test_failures: tests/test_native_kernel_failures.c native/kernel/kernel.c native/kernel/batch.c native/kernel/constructor.c native/kernel/reference.c native/kernel/reference.h native/kernel/kernel.h native/kernel/pair.c native/kernel/observe.c $(KERNEL_PAIR_IMAGE) $(KERNEL_WORD_IMAGE) $(KERNEL_OBSERVE_IMAGE) $(KERNEL_CONSTRUCTOR_IMAGE) $(KERNEL_BATCH_IMAGE) $(KERNEL_LIBRARY)
	$(CC) $(CPPFLAGS) $(KERNEL_CFLAGS) $(KERNEL_PRIVATE_INCLUDES) -UNDEBUG native/kernel/kernel.c native/kernel/batch.c native/kernel/constructor.c native/kernel/reference.c native/kernel/pair.c native/kernel/observe.c $< $(KERNEL_PAIR_IMAGE) $(KERNEL_WORD_IMAGE) $(KERNEL_OBSERVE_IMAGE) $(KERNEL_CONSTRUCTOR_IMAGE) $(KERNEL_BATCH_IMAGE) $(KERNEL_LIBRARY) -Wl,--wrap=malloc -Wl,--wrap=calloc -Wl,--wrap=realloc -pthread -o $@
.PHONY: test-native-kernel-failures
test-native-kernel-failures: $(KERNEL_BUILD)/test_failures
	@$<

$(KERNEL_BUILD)/test_dag: tests/test_native_kernel_dag.c $(KERNEL_MATCH_SRC) native/kernel/kernel.c native/kernel/batch.c native/kernel/constructor.c native/kernel/reference.c native/kernel/pair.c native/kernel/observe.c $(KERNEL_PAIR_IMAGE) $(KERNEL_WORD_IMAGE) $(KERNEL_OBSERVE_IMAGE) $(KERNEL_CONSTRUCTOR_IMAGE) $(KERNEL_BATCH_IMAGE) $(KERNEL_LIBRARY) $(BUILD_CONFIG_HEADER)
	$(CC) $(CPPFLAGS) -DCETTA_TEST_HOOKS=1 -DCETTA_RUNTIME_STATS_IMPL=1 $(CFLAGS) $(KERNEL_PRIVATE_INCLUDES) -UNDEBUG -ffunction-sections -fdata-sections -Wl,--gc-sections -o $@ $< $(KERNEL_MATCH_SRC) native/kernel/kernel.c native/kernel/batch.c native/kernel/constructor.c native/kernel/reference.c native/kernel/pair.c native/kernel/observe.c $(KERNEL_PAIR_IMAGE) $(KERNEL_WORD_IMAGE) $(KERNEL_OBSERVE_IMAGE) $(KERNEL_CONSTRUCTOR_IMAGE) $(KERNEL_BATCH_IMAGE) $(KERNEL_LIBRARY) $(STANDALONE_LDFLAGS) -pthread
.PHONY: test-native-kernel-dag benchmark-native-kernel-dag
test-native-kernel-dag: $(KERNEL_BUILD)/test_dag
	@$<
benchmark-native-kernel-dag: test-native-kernel-dag
	@set -e; for run in 1 2 3; do $(KERNEL_BUILD)/test_dag --bench; done

$(KERNEL_BUILD)/test_constructor: tests/test_native_kernel_constructor.c native/kernel/kernel.c native/kernel/batch.c native/kernel/constructor.c native/kernel/constructor.h native/kernel/reference.c native/kernel/reference.h native/kernel/kernel.h native/kernel/kernel_private.h native/kernel/pair.c native/kernel/observe.c $(KERNEL_PAIR_IMAGE) $(KERNEL_WORD_IMAGE) $(KERNEL_OBSERVE_IMAGE) $(KERNEL_CONSTRUCTOR_IMAGE) $(KERNEL_BATCH_IMAGE) $(KERNEL_LIBRARY)
	$(CC) $(CPPFLAGS) $(KERNEL_CFLAGS) $(KERNEL_PRIVATE_INCLUDES) -UNDEBUG native/kernel/kernel.c native/kernel/batch.c native/kernel/constructor.c native/kernel/reference.c native/kernel/pair.c native/kernel/observe.c $< $(KERNEL_PAIR_IMAGE) $(KERNEL_WORD_IMAGE) $(KERNEL_OBSERVE_IMAGE) $(KERNEL_CONSTRUCTOR_IMAGE) $(KERNEL_BATCH_IMAGE) $(KERNEL_LIBRARY) -pthread -o $@
.PHONY: test-native-kernel-constructor
test-native-kernel-constructor: $(KERNEL_BUILD)/test_constructor
	@$<

$(KERNEL_BUILD)/test_session $(KERNEL_BUILD)/test_reference $(KERNEL_BUILD)/test_decide $(KERNEL_BUILD)/test_failures $(KERNEL_MATCH_TESTS) $(KERNEL_BUILD)/test_dag: native/kernel/kernel_private.h native/kernel/constructor.h native/kernel/reference.h

.PHONY: benchmark-native-kernel-constructor
benchmark-native-kernel-constructor: test-native-kernel-constructor
	@set -e; for run in 1 2 3; do $(KERNEL_BUILD)/test_constructor --bench; done

$(KERNEL_BUILD)/matcher_reference_leak.c: src/match.c tools/plant_kernel_mutant.py
	python3 tools/plant_kernel_mutant.py matcher $< $@
$(KERNEL_BUILD)/scope_layout_mutant.h: native/kernel/pair_layout.generated.h tools/plant_kernel_mutant.py
	python3 tools/plant_kernel_mutant.py scope $< $@
$(KERNEL_BUILD)/test_matcher_leak: tests/kernel_match_frames.c tests/native_kernel_matching_runner.h $(KERNEL_BUILD)/matcher_reference_leak.c $(KERNEL_MATCH_SRC) native/kernel/kernel.c native/kernel/batch.c native/kernel/constructor.c native/kernel/reference.c native/kernel/pair.c native/kernel/observe.c $(KERNEL_PAIR_IMAGE) $(KERNEL_WORD_IMAGE) $(KERNEL_OBSERVE_IMAGE) $(KERNEL_CONSTRUCTOR_IMAGE) $(KERNEL_BATCH_IMAGE) $(KERNEL_LIBRARY) $(BUILD_CONFIG_HEADER)
	$(CC) $(CPPFLAGS) -DCETTA_TEST_HOOKS=1 -DCETTA_RUNTIME_STATS_IMPL=1 $(CFLAGS) $(KERNEL_PRIVATE_INCLUDES) -UNDEBUG -ffunction-sections -fdata-sections -Wl,--gc-sections -o $@ $< $(filter-out src/match.c,$(KERNEL_MATCH_SRC)) $(KERNEL_BUILD)/matcher_reference_leak.c native/kernel/kernel.c native/kernel/batch.c native/kernel/constructor.c native/kernel/reference.c native/kernel/pair.c native/kernel/observe.c $(KERNEL_PAIR_IMAGE) $(KERNEL_WORD_IMAGE) $(KERNEL_OBSERVE_IMAGE) $(KERNEL_CONSTRUCTOR_IMAGE) $(KERNEL_BATCH_IMAGE) $(KERNEL_LIBRARY) $(STANDALONE_LDFLAGS) -pthread
$(KERNEL_BUILD)/test_scope_layout_mutant: tests/test_native_kernel_pair.c $(KERNEL_BUILD)/scope_layout_mutant.h native/kernel/pair.c $(KERNEL_PAIR_IMAGE) $(KERNEL_WORD_IMAGE) $(KERNEL_LIBRARY)
	$(CC) $(CPPFLAGS) $(KERNEL_CFLAGS) $(KERNEL_PRIVATE_INCLUDES) -UNDEBUG -include $(KERNEL_BUILD)/scope_layout_mutant.h native/kernel/pair.c $< $(KERNEL_PAIR_IMAGE) $(KERNEL_WORD_IMAGE) $(KERNEL_LIBRARY) -pthread -o $@
.PHONY: test-native-kernel-mutations
test-native-kernel-mutations: $(KERNEL_BUILD)/test_matcher_leak $(KERNEL_BUILD)/test_scope_layout_mutant
	@set +e; $(KERNEL_BUILD)/test_matcher_leak x86 > $(KERNEL_BUILD)/matcher_leak.log 2>&1; status=$$?; set -e; \
		test "$$status" = 1; grep -q 'native matching sentinel: C=' $(KERNEL_BUILD)/matcher_leak.log; \
		echo 'PASS: strict native mode detects a reference-matcher leak'
	@set +e; $(KERNEL_BUILD)/test_scope_layout_mutant > $(KERNEL_BUILD)/scope_layout.log 2>&1; status=$$?; set -e; \
		test "$$status" != 0; grep -q 'pair phase' $(KERNEL_BUILD)/scope_layout.log; \
		echo 'PASS: the independent policy oracle detects a changed scope coordinate'

$(KERNEL_BUILD)/test_batch: tests/test_native_kernel_batch.c native/kernel/batch.c native/kernel/batch.h $(KERNEL_BATCH_IMAGE)
	$(CC) $(CPPFLAGS) $(KERNEL_CFLAGS) -UNDEBUG tests/test_native_kernel_batch.c native/kernel/batch.c $(KERNEL_BATCH_IMAGE) -o $@
.PHONY: test-native-kernel-batch
test-native-kernel-batch: $(KERNEL_BUILD)/test_batch
	@$<

$(KERNEL_BUILD)/bench_resident: tests/tcalc/tcalc_kernel_decide_test.c tests/tcalc/tcalc_decide_test.c $(TCALC_CORE_SRC) $(TCALC_UNIT) $(TCALC_LINK) native/kernel/kernel.c native/kernel/batch.c native/kernel/constructor.c native/kernel/pair.c native/kernel/observe.c native/kernel/reference.c native/kernel/tcalc_bridge.h native/kernel/tcalc_native.c $(KERNEL_TCALC_IMAGES) $(KERNEL_PAIR_IMAGE) $(KERNEL_WORD_IMAGE) $(KERNEL_OBSERVE_IMAGE) $(KERNEL_CONSTRUCTOR_IMAGE) $(KERNEL_BATCH_IMAGE) $(KERNEL_LIBRARY)
	$(CC) $(CPPFLAGS) $(CFLAGS) $(KERNEL_PRIVATE_INCLUDES) -UNDEBUG -D_POSIX_C_SOURCE=200809L -Inative/tcalc \
		tests/tcalc/tcalc_kernel_decide_test.c $(TCALC_TEST_INCLUDES) $(TCALC_CORE_SRC) native/tcalc/tcalc_syntax.c $(TCALC_LINK) \
		native/kernel/kernel.c native/kernel/batch.c native/kernel/constructor.c native/kernel/pair.c native/kernel/observe.c native/kernel/reference.c native/kernel/tcalc_native.c $(KERNEL_TCALC_IMAGES) $(KERNEL_PAIR_IMAGE) $(KERNEL_WORD_IMAGE) $(KERNEL_OBSERVE_IMAGE) $(KERNEL_CONSTRUCTOR_IMAGE) $(KERNEL_BATCH_IMAGE) $(KERNEL_LIBRARY) -pthread -o $@
.PHONY: benchmark-native-kernel-resident
benchmark-native-kernel-resident: $(KERNEL_BUILD)/bench_resident
	@set -e; for case in --bench --bench-product; do for mode in c x86 hybrid; do "$<" "$$mode" "$$case"; done; done

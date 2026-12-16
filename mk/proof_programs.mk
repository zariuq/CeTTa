# Source programs, their deployable Transform files and scoped observations.
PROOF_OPS_TEST = runtime/test-proof-programs-$(BUILD_OBJ_TAG)$(if $(filter 1,$(ENABLE_RUNTIME_STATS)),-runtime-stats,)
PROOF_MG_CHECK = $(MEGALODON_TEST_DIR)/mg-check
PROOF_HOL_GENERATOR = $(HOL_LIGHT_TEST_DIR)/gen_streams
PROOF_HOL_PROBES = $(HOL_LIGHT_TEST_DIR)/fuzz_gen
MEGALODON_EXAMPLES ?= $(METTAPEDIA_LEAN_CHECKOUT)/../../megalodon/examples

.PHONY: test-proof-programs regenerate-proof-programs test-proof-engines
$(PROOF_OPS_TEST): tests/support/test_proof_programs.c $(filter-out src/main.%,$(CONFIG_BIN_OBJ)) $(BRIDGE_DEPS)
	$(CC) $(CPPFLAGS) $(CFLAGS) $< $(filter-out src/main.%,$(CONFIG_BIN_OBJ)) $(LDFLAGS) -o $@

test-proof-programs: $(BIN) $(PROOF_OPS_TEST)
	$(PROOF_OPS_TEST)
	python3 tests/test_proof_qualification.py
	python3 tests/check_proof_programs.py "$(abspath $(BIN))" "$(abspath $(METTAPEDIA_LEAN_CHECKOUT)/../..)"

regenerate-proof-programs: $(BIN)
	python3 tests/check_proof_programs.py "$(abspath $(BIN))" "$(abspath $(METTAPEDIA_LEAN_CHECKOUT)/../..)" --write

test-proof-engines: test-proof-programs $(PROOF_MG_CHECK) $(PROOF_HOL_GENERATOR) $(PROOF_HOL_PROBES)
	@test -n "$(LEAN_ARENA_SUITE)" || { echo "Set LEAN_ARENA_SUITE to the extracted Arena corpus" >&2; exit 2; }
	python3 tests/check_proof_engines.py "$(abspath $(BIN))" --matrix \
		--arena "$(LEAN_ARENA_SUITE)" --examples "$(MEGALODON_EXAMPLES)" \
		--gen-streams "$(PROOF_HOL_GENERATOR)" --hol-probes "$(PROOF_HOL_PROBES)" --mg-check "$(PROOF_MG_CHECK)"

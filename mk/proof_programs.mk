# Source programs, their deployable Transform files and scoped observations.
PROOF_OPS_TEST = runtime/test-proof-programs-$(BUILD_OBJ_TAG)$(if $(filter 1,$(ENABLE_RUNTIME_STATS)),-runtime-stats,)
MM0_ENGINES_TEST = runtime/test-mm0-holes-engines-$(BUILD_OBJ_TAG)$(if $(filter 1,$(ENABLE_RUNTIME_STATS)),-runtime-stats,)
PROOF_MG_CHECK = $(MEGALODON_TEST_DIR)/mg-check
PROOF_HOL_GENERATOR = $(HOL_LIGHT_TEST_DIR)/gen_streams
PROOF_HOL_PROBES = $(HOL_LIGHT_TEST_DIR)/fuzz_gen
MEGALODON_EXAMPLES ?= $(METTAPEDIA_LEAN_CHECKOUT)/../../megalodon/examples

.PHONY: test-proof-programs regenerate-proof-programs test-proof-engines test-proof-hosts
$(PROOF_OPS_TEST): tests/support/test_proof_programs.c $(filter-out src/main.%,$(CONFIG_BIN_OBJ)) $(BRIDGE_DEPS)
	$(CC) $(CPPFLAGS) $(CFLAGS) $< $(filter-out src/main.%,$(CONFIG_BIN_OBJ)) $(LDFLAGS) -o $@

# Proofs with holes, read by the engines of both definitions.
$(MM0_ENGINES_TEST): tests/mm0/test_mm0_holes.c tests/mm0/mmb_file.h $(filter-out src/main.%,$(CONFIG_BIN_OBJ)) $(BRIDGE_DEPS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DMM0_WITH_ENGINES -Inative/mm0 $< $(filter-out src/main.%,$(CONFIG_BIN_OBJ)) $(LDFLAGS) -o $@

test-proof-programs: $(BIN) $(PROOF_OPS_TEST) $(MM0_ENGINES_TEST)
	$(PROOF_OPS_TEST)
	$(MM0_ENGINES_TEST)
	python3 tests/test_proof_qualification.py
	python3 tests/check_proof_programs.py "$(abspath $(BIN))" "$(abspath $(METTAPEDIA_LEAN_CHECKOUT)/../..)"

regenerate-proof-programs: $(BIN)
	python3 tests/check_proof_programs.py "$(abspath $(BIN))" "$(abspath $(METTAPEDIA_LEAN_CHECKOUT)/../..)" --write

# Compile the deliberately changed sources into a separate test executable.
# No override for deployed programs is exposed to a proof document.
.PHONY: test-proof-mutations
test-proof-mutations: $(BIN) $(CONFIG_BIN_OBJ) $(BRIDGE_DEPS) $(JSON_SOURCE_EMBED_TOOL_V1)
	@set -eu; d=$$(mktemp -d runtime/proof-changes.XXXXXX); trap 'rm -rf "$$d"' EXIT; \
	mp="$(abspath $(METTAPEDIA_LEAN_CHECKOUT)/../..)"; \
	python3 tests/check_proof_mutations.py build "$(abspath $(BIN))" "$$mp" "$$d"; \
	for engine in metta derived; do \
		path="$$d/$$engine"; \
		$(call embed_proof_programs,"$$path/$(PROOF_INCLUDE)","$$path"); \
		$(CC) -I"$$path" $(CPPFLAGS) $(CFLAGS) src/proof_program.c \
			$(filter-out src/proof_program.%,$(CONFIG_BIN_OBJ)) $(LDFLAGS) -o "$$path/checker"; \
	done; \
	python3 tests/check_proof_mutations.py check "$(abspath $(BIN))" "$$mp" "$$d"

.PHONY: test-lean-standalone
test-lean-standalone: $(BIN)
	python3 tests/lean/check_standalone.py "$(abspath $(BIN))"

.PHONY: test-lean-conversion
test-lean-conversion: $(BIN) $(CONFIG_BIN_OBJ) $(BRIDGE_DEPS) $(JSON_SOURCE_EMBED_TOOL_V1)
	@set -eu; d=$$(mktemp -d runtime/conversion-changes.XXXXXX); trap 'rm -rf "$$d"' EXIT; \
	mp="$(abspath $(METTAPEDIA_LEAN_CHECKOUT)/../..)"; \
	python3 tests/lean/check_conversion_page.py build "$(abspath $(BIN))" "$$mp" "$$d"; \
	for label in proof eta beta; do \
		path="$$d/$$label"; \
		$(call embed_proof_programs,"$$path/$(PROOF_INCLUDE)","$$path"); \
		$(CC) -I"$$path" $(CPPFLAGS) $(CFLAGS) src/proof_program.c \
			$(filter-out src/proof_program.%,$(CONFIG_BIN_OBJ)) $(LDFLAGS) -o "$$path/checker"; \
	done; \
	python3 tests/lean/check_conversion_page.py check "$(abspath $(BIN))" "$$mp" "$$d"

test-proof-hosts: $(BIN)
	python3 tests/check_proof_hosts.py "$(abspath $(BIN))" "$(abspath $(METTAPEDIA_LEAN_CHECKOUT)/../..)"
	python3 tests/mm0/test_stream.py "$(abspath $(BIN))"

test-proof-engines: test-proof-programs test-proof-mutations test-lean-conversion test-proof-hosts $(PROOF_MG_CHECK) $(PROOF_HOL_GENERATOR) $(PROOF_HOL_PROBES)
	@test -n "$(LEAN_ARENA_SUITE)" || { echo "Set LEAN_ARENA_SUITE to the extracted Arena corpus" >&2; exit 2; }
	python3 tests/check_proof_engines.py "$(abspath $(BIN))" --matrix \
		--arena "$(LEAN_ARENA_SUITE)" --examples "$(MEGALODON_EXAMPLES)" \
		--gen-streams "$(PROOF_HOL_GENERATOR)" --hol-probes "$(PROOF_HOL_PROBES)" --mg-check "$(PROOF_MG_CHECK)"

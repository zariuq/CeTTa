# Whole documents of the four proof languages, on the command line and in MeTTa.
PROOF_HOL_GENERATOR = $(HOL_LIGHT_TEST_DIR)/gen_streams
MEGALODON_EXAMPLES ?= $(METTAPEDIA_LEAN_CHECKOUT)/../../megalodon/examples

.PHONY: test-lean-standalone
test-lean-standalone: $(BIN)
	python3 tests/lean/check_standalone.py "$(abspath $(BIN))"

.PHONY: test-proof-hosts
test-proof-hosts: $(BIN)
	python3 tests/check_proof_hosts.py "$(abspath $(BIN))" "$(abspath $(METTAPEDIA_LEAN_CHECKOUT)/../..)"
	python3 tests/mm0/test_stream.py "$(abspath $(BIN))"

.PHONY: test-proof-documents
test-proof-documents: test-proof-hosts test-hol-light-probes $(PROOF_HOL_GENERATOR)
	@test -n "$(LEAN_ARENA_SUITE)" || { echo "Set LEAN_ARENA_SUITE to the extracted Arena corpus" >&2; exit 2; }
	python3 tests/test_proof_qualification.py
	python3 tests/check_proof_documents.py "$(abspath $(BIN))" \
		--arena "$(LEAN_ARENA_SUITE)" --examples "$(MEGALODON_EXAMPLES)" \
		--gen-streams "$(PROOF_HOL_GENERATOR)"

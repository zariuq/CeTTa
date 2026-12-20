PROLOG_SESSION_TEST := runtime/test_prolog_session-$(BUILD_OBJ_TAG)$(if $(filter 1,$(ENABLE_RUNTIME_STATS)),-runtime-stats,)
.PHONY: test-prolog
test-prolog: $(BIN) $(PROLOG_SESSION_TEST)
	@$(call cetta_exec,./$(PROLOG_SESSION_TEST))
	@python3 tests/prolog/check.py ./$(BIN)
	@python3 tests/prolog/swi.py ./$(BIN)
	@python3 tests/prolog/control.py ./$(BIN)
	@python3 tests/prolog/operators.py ./$(BIN)
	@python3 tests/prolog/inventory.py ./$(BIN)

$(PROLOG_SESSION_TEST): tests/prolog/session.c $(FALLBACK_EVAL_TEST_LINK_OBJ) $(BRIDGE_DEPS) $(BUILD_CONFIG_HEADER)
	$(CC) $(CPPFLAGS) $(CFLAGS) -o $@ $< $(FALLBACK_EVAL_TEST_LINK_OBJ) $(BRIDGE_DEPS) \
		$(LDFLAGS) -Wl,--wrap=arena_try_reserve,--wrap=realloc,--wrap=malloc \
		-Wl,--wrap=term_graph_match_compounds,--wrap=cetta_unify_compounds

SUITE_CORRECTNESS_GATES += test-prolog

# An observation build of the command line. Its Prolog objects record which
# representation executes each entered goal (native/prolog/observe.h). The
# ordinary executable is built without observation and is left unchanged.
PROLOG_OBSERVE_OBJ := $(patsubst native/prolog/%.c,runtime/prolog-observe/%.$(BUILD_OBJ_TAG).o,\
	$(filter native/prolog/%.c,$(SRC)) native/prolog/observe.c)
PROLOG_OBSERVE_BIN := runtime/cetta-prolog-observe-$(BUILD_OBJ_TAG)
runtime/prolog-observe/%.$(BUILD_OBJ_TAG).o: native/prolog/%.c $(BUILD_CONFIG_HEADER)
	$(call compile_c_object,$(CPPFLAGS) -DCETTA_PROLOG_OBSERVE=1 $(CFLAGS) $(DEPFLAGS))
-include $(PROLOG_OBSERVE_OBJ:.o=.d)

$(PROLOG_OBSERVE_BIN): $(filter-out native/prolog/%,$(CONFIG_BIN_OBJ)) $(PROLOG_OBSERVE_OBJ) \
		$(BRIDGE_DEPS) $(CETTA_DYNAMIC_EXPORTS)
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o $@ $(filter-out $(CETTA_DYNAMIC_EXPORTS),$^) \
		$(LDFLAGS) $(if $(filter 1,$(LIB_PROLOG_ENABLED)),-Wl$(comma)--wrap=PL_open_query \
		-Wl$(comma)--wrap=PL_call_predicate -Wl$(comma)--wrap=PL_call)

.PHONY: test-prolog-entry
test-prolog: test-prolog-entry
test-prolog-entry: $(BIN)
	@python3 tests/prolog/entry.py ./$(BIN)

.PHONY: test-prolog-redefinition
test-prolog: test-prolog-redefinition
test-prolog-redefinition: $(BIN)
	@python3 tests/prolog/redefinition.py ./$(BIN)

.PHONY: test-prolog-growth
test-prolog: test-prolog-growth
test-prolog-growth: $(BIN)
	@$(call cetta_exec,./$(BIN)) --lang prolog --profile swi tests/prolog/growth.pl

.PHONY: test-prolog-reference
test-prolog-reference: $(BIN)
	@python3 tests/prolog/reference.py ./$(BIN) "$(METTAPEDIA_LEAN_CHECKOUT)"
	@python3 tests/prolog/translation_keys.py --swipl
	@python3 tests/prolog/cleanup.py ./$(BIN)
	@python3 tests/prolog/entry.py ./$(BIN) --swipl swipl
	@python3 tests/prolog/redefinition.py ./$(BIN) --swipl swipl

PROLOG_ATOMS_BENCH := runtime/bench_prolog_atoms-$(BUILD_OBJ_TAG)$(if $(filter 1,$(ENABLE_RUNTIME_STATS)),-runtime-stats,)
.PHONY: bench-prolog-atoms
bench-prolog-atoms: $(PROLOG_ATOMS_BENCH)
	@$(call cetta_exec,./$(PROLOG_ATOMS_BENCH))

$(PROLOG_ATOMS_BENCH): benchmarks/prolog/embedding.c $(FALLBACK_EVAL_TEST_LINK_OBJ) $(BRIDGE_DEPS) $(BUILD_CONFIG_HEADER)
	$(CC) $(CPPFLAGS) $(CFLAGS) -o $@ $< $(FALLBACK_EVAL_TEST_LINK_OBJ) $(BRIDGE_DEPS) $(LDFLAGS)

.PHONY: test-prolog-provider
test-prolog: test-prolog-provider
test-prolog-provider: $(BIN)
	@python3 tests/prolog/provider.py ./$(BIN)
	@python3 tests/prolog/translation_keys.py ./$(BIN)

# Observe C calls across the foreign boundary in the reference binary only.
# Keep the two links in separate configurations and the public binary intact.
PROLOG_PETTA_RESULTS ?= runtime/prolog-petta-examples
PROLOG_PETTA_TRACE := runtime/prolog-petta-trace-$(BUILD_OBJ_TAG)
PROLOG_PETTA_BC ?=
PROLOG_PETTA_PROOF_ARGS ?=

.PHONY: test-prolog-petta-examples test-prolog-petta-native bench-prolog-petta
test-prolog-petta-examples bench-prolog-petta:
	@$(MAKE) --no-print-directory BUILD=cpython ENABLE_LIB_PROLOG=0 \
		PROLOG_PETTA_TIMING=$(if $(filter bench-prolog-petta,$@),1,0) test-prolog-petta-native
ifneq ($(strip $(PROLOG_PETTA_BC)),)
	$(if $(filter bench-prolog-petta,$@),@$(MAKE) --no-print-directory bench-prolog-petta-proofs)
endif

# The same translator runs on SWI and on CeTTa without the foreign library.
# Native PeTTa supplies a third observation of the original MeTTa program.
.PHONY: bench-prolog-petta-proofs prolog-petta-proofs
bench-prolog-petta-proofs:
	@test -n "$(strip $(PROLOG_PETTA_BC))" || \
		{ echo 'set PROLOG_PETTA_BC to ai-mathematician/phase2/bc'; exit 1; }
	@$(MAKE) --no-print-directory BUILD=cpython ENABLE_LIB_PROLOG=0 prolog-petta-proofs

ifeq ($(LIB_PROLOG_ENABLED),0)
prolog-petta-proofs: $(CONFIG_BIN) petta-corpus-root
	@python3 -B benchmarks/prolog/petta_proofs.py --native "$(CONFIG_BIN)" \
		--petta-dir "$(PETTA_CORPUS_ROOT)" --bc-dir "$(PROLOG_PETTA_BC)" --load \
		--out "$(PROLOG_PETTA_RESULTS)/proofs.json" $(PROLOG_PETTA_PROOF_ARGS)

test-prolog-petta-native: $(CONFIG_BIN) petta-corpus-root
	@$(MAKE) --no-print-directory BUILD=cpython ENABLE_LIB_PROLOG=1 \
		PROLOG_PETTA_CANDIDATE="$(CONFIG_BIN)" test-prolog-petta-compare
else
$(PROLOG_PETTA_TRACE): tests/prolog/trace_swi.c $(CONFIG_BIN_OBJ) $(BRIDGE_DEPS) $(CETTA_DYNAMIC_EXPORTS)
	$(CC) $(CPPFLAGS) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o $@ $< $(CONFIG_BIN_OBJ) \
		$(BRIDGE_DEPS) $(LDFLAGS) -Wl,--wrap=PL_open_query,--wrap=PL_call_predicate,--wrap=PL_call

.PHONY: test-prolog-petta-compare
test-prolog-petta-compare: $(PROLOG_PETTA_TRACE)
	@PYTHONDONTWRITEBYTECODE=1 python3 tests/prolog/petta_examples.py \
		--petta-dir "$(PETTA_CORPUS_ROOT)" --native "$(PROLOG_PETTA_CANDIDATE)" \
		--foreign "$<" --out "$(PROLOG_PETTA_RESULTS)"
ifeq ($(PROLOG_PETTA_TIMING),1)
	@PYTHONDONTWRITEBYTECODE=1 python3 benchmarks/prolog/petta.py \
		--petta-dir "$(PETTA_CORPUS_ROOT)" --native "$(PROLOG_PETTA_CANDIDATE)" \
		--foreign "$(CONFIG_BIN)" --calls "$(PROLOG_PETTA_RESULTS)/calls.json"
test-prolog-petta-compare: $(CONFIG_BIN)
endif
endif

.PHONY: bench-prolog-petta-reader
bench-prolog-petta-reader: $(CONFIG_BIN) petta-corpus-root
	@PYTHONDONTWRITEBYTECODE=1 python3 benchmarks/prolog/reader.py \
		--petta-dir "$(PETTA_CORPUS_ROOT)" --native "$(CONFIG_BIN)"

.PHONY: probe-prolog-petta-coverage
probe-prolog-petta-coverage: petta-corpus-root
	@PYTHONDONTWRITEBYTECODE=1 python3 tests/prolog/petta_coverage.py \
		--petta-dir "$(PETTA_CORPUS_ROOT)" --out "$(PROLOG_PETTA_RESULTS)/reference"

.PHONY: test-prolog-petta-lifetimes
test-prolog-petta-lifetimes:
	@swipl -q -f none -s tests/prolog/petta_lifetimes.pl -g petta_lifetimes -t halt
	@echo "PASS: SWI-PeTTa reference cleanup, mutable boxes, clause references and scoped snapshots"

.PHONY: test-prolog-petta-conformance test-prolog-petta-reference
test-prolog-petta-conformance: test-prolog-petta-lifetimes
	@$(MAKE) --no-print-directory BUILD=cpython ENABLE_LIB_PROLOG=0 test-prolog-petta-reference

ifeq ($(LIB_PROLOG_ENABLED),0)
test-prolog-petta-reference: $(CONFIG_BIN) petta-corpus-root
	@PYTHONDONTWRITEBYTECODE=1 python3 tests/prolog/petta_coverage.py \
		--petta-dir "$(PETTA_CORPUS_ROOT)" --out "$(PROLOG_PETTA_RESULTS)/reference" \
		--native "$(CONFIG_BIN)"
endif

# Exercise the original application through its Prolog entry point.
# This comparison is independent of the two --lang petta providers.
.PHONY: test-prolog-petta-programs prolog-petta-programs test-prolog-petta-upstream prolog-petta-upstream
test-prolog-petta-programs test-prolog-petta-upstream:
	@$(MAKE) --no-print-directory BUILD=cpython ENABLE_LIB_PROLOG=0 $(patsubst test-%,%,$@)

ifeq ($(LIB_PROLOG_ENABLED),0)
prolog-petta-upstream: $(CONFIG_BIN) petta-corpus-root
	@PYTHONDONTWRITEBYTECODE=1 python3 tests/prolog/petta_programs.py --upstream \
		--petta-dir "$(PETTA_CORPUS_ROOT)" --out "$(PROLOG_PETTA_RESULTS)/upstream" \
		--native "$(CONFIG_BIN)"

prolog-petta-programs: $(CONFIG_BIN) petta-corpus-root
	@PYTHONDONTWRITEBYTECODE=1 python3 tests/prolog/petta_programs.py \
		--petta-dir "$(PETTA_CORPUS_ROOT)" --out "$(PROLOG_PETTA_RESULTS)/programs" \
		--native "$(CONFIG_BIN)"
endif

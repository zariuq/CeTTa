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

# Cesta checks the declaration and emits the same operations for the
# native signature table, the compiler's permissions and MeTTa queries.
PROLOG_TERM_TESTS = native/prolog/term_tests.module
PROLOG_TERM_TEST_ROWS = native/prolog/term_tests.generated.h
.PHONY: check-prolog-term-tests generate-prolog-term-tests prolog-term-test-effects
check-cesta: check-prolog-term-tests
ifeq ($(CESTA_BUILD),1)
test-prolog: check-prolog-term-tests
endif

prolog-term-test-effects: $(CESTA_CHECKER) $(PROLOG_TERM_TESTS)
	@"$(CESTA_CHECKER)" operations metta "$(PROLOG_TERM_TESTS)" Operations

generate-prolog-term-tests check-prolog-term-tests: $(CESTA_CHECKER) $(PROLOG_TERM_TESTS)
	@set -eu; \
	dir=$$(mktemp -d runtime/prolog-operations.XXXXXXXX); \
	trap 'rm -f -- "$$dir/rows" "$$dir/terms.h" "$$dir/guards.h" "$$dir/check.metta"; rmdir "$$dir"' EXIT; \
	tool="$(CESTA_CHECKER)"; unit="$(PROLOG_TERM_TESTS)"; \
	"$$tool" operations check "$$unit" Operations > "$$dir/check.metta"; \
	"$$tool" operations header "$$unit" Operations -o "$$dir/guards.h"; \
	"$$tool" operations tables "$$unit" Operations > "$$dir/rows"; \
	"$$tool" tables header "$$dir/rows" -o "$$dir/terms.h"; \
	cat "$$dir/guards.h" >> "$$dir/terms.h"; \
	if test "$@" = generate-prolog-term-tests; then \
		cp "$$dir/terms.h" "$(PROLOG_TERM_TEST_ROWS)"; \
	else \
		cmp "$(PROLOG_TERM_TEST_ROWS)" "$$dir/terms.h"; \
		"$$tool" operations metta "$$unit" Operations >> "$$dir/check.metta"; \
		cat tests/prolog/term_test_contract.metta >> "$$dir/check.metta"; \
		report=$$($(CETTA_BIN_INVOKE) --lang he --profile extended --no-results "$$dir/check.metta"); \
		printf '%s\n' "$$report" | grep -Fx 'PASS: 11 unary term tests, nine tag guards, two structural checks'; \
	fi
check-prolog-term-tests: $(BIN) tests/prolog/term_test_contract.metta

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
	@$(call cetta_exec,./$(BIN)) --lang prolog --profile swi tests/prolog/growth_goals.pl

# Terms that change in place, and the growth of bindings to big terms.
.PHONY: test-prolog-terms
test-prolog: test-prolog-terms
test-prolog-terms: $(BIN)
	@$(call cetta_exec,./$(BIN)) --lang prolog --profile swi tests/prolog/assignment.pl
	@$(call cetta_exec,./$(BIN)) --lang prolog --profile swi tests/prolog/growth_terms.pl

# What goals answer in SWI-Prolog, too. Some of them make errors on purpose,
# whose messages are not shown.
PROLOG_LAWS := load_messages sandboxed_loads sandbox_ways_out table_modes determinism tail_determinism choice_entry modes goals modules records terms loading brace_operators \
	grammars grammar_scans grammar_words expanded_choices sicstus_lists \
	grammar_groups messages dicts \
	tries table_views numbers dates text files pipes libraries programs occurs_check listing questions breakpoints \
	trace_settings trace_ports trace_frames collector_turns saved_views \
	rule_choice signals posted_signals operators program_operators inherited promised unknown_names \
	clauses clause_slots inspection abolished assoc attribute_goals basics calls caught closed_calls guarded_prefixes colours command_line \
	blobs builtin_links class_answers counters debug_topics directed_graphs flags flag_effects folds found_predicates functions \
	demand_columns ground_paths guarded_results private_equations private_lengths private_prefixes retained_lists \
	generated_atoms goals_in_formats graphs history in_use interrupts iris lambdas \
	lazy_iterators library_helpers library_index library_places library_support licenses \
	listeners transaction_events replacing_source marks matching_rules module_programs names old_names ordered_sets packs \
	phrases predicate_options profiles prompt prompt_text quotation_text quotation_json quotation_strings \
	random_choices random_clauses \
	random_functions reading resources sandboxed_goals source_terms sources streams styles syntax \
	term_graphs terminal themes trees unit_tests uris whole_programs woken wrapped writing pretty_terms \
	json_texts settings broadcasts code_terms named_fields base64_texts addresses \
	former_names character_kinds code_lists shell_commands option_tables csv_tables \
	quintus_names concurrent_goals mailboxes engines threads thread_tools thread_settings module_waits worker_stacks \
	capacity dialects often_called often_called_changing stack_parameters \
	measurements numbered_terms old_formats printed_text unique_identifiers xsb \
	first_unifications older_sets pushed_operators base32_texts temporary_modules \
	arithmetic_functions coinductive_goals read_sentences exception_kinds identifier_parts \
	current_tables table_statistics table_events table_wrappers table_limits table_sizes \
	well_founded guarded_totals quantified_joins selected_rows table_feedback subsumptive_calls shared_tables directives \
	continuations continuations_changing random_effects \
	persistent_facts macro_terms code_walks halting undo limits increval integer_sets integer_domains \
	reading_words program_checks changed_files cross_references source_colours source_sites live_frames choice_frames \
	exception_hook trace_points table_readers table_scopes table_captures table_captures_changing small_libraries \
	integer_operations reified_relations global_constraints labelings waiting_constraints \
	known_integers known_integers_changing constraint_events \
	compiled_constraints linear_programs boolean_constraints
ifeq ($(ENABLE_CPYTHON),1)
PROLOG_LAWS += python
endif
.PHONY: test-prolog-laws
test-prolog: test-prolog-laws
test-prolog-laws: $(BIN)
	@for laws in $(PROLOG_LAWS); do \
		$(call cetta_exec,./$(BIN)) --lang prolog --profile swi tests/prolog/$$laws.pl \
			2>/dev/null || exit 1; \
	done
	@PYTHONDONTWRITEBYTECODE=1 python3 tests/support/check_tabled_absence.py ./$(BIN) --prolog
	@$(call cetta_exec,./$(BIN)) --lang prolog --profile swi tests/prolog/pretty_hooks.pl
	@$(call cetta_exec,./$(BIN)) --lang prolog --profile swi tests/prolog/thread_inspection.pl

# Calls that run as compiled functions give what the search gives.
.PHONY: test-prolog-compiled-calls
test-prolog: test-prolog-compiled-calls
test-prolog-compiled-calls: $(BIN)
	@python3 tests/prolog/compiled_calls.py ./$(BIN)

# A program sees the same whether memory is collected or not.
.PHONY: test-prolog-collection
test-prolog: test-prolog-collection
test-prolog-collection: $(BIN)
	@$(call cetta_exec,./$(BIN)) --lang prolog --profile swi tests/prolog/collection.pl
	@$(call cetta_exec,./$(BIN)) --lang prolog --profile swi tests/prolog/collection_changes.pl

# Programs as processes of their own, and at a terminal.
.PHONY: test-prolog-processes
test-prolog: test-prolog-processes
test-prolog-processes: $(BIN)
	@python3 tests/prolog/processes.py ./$(BIN)
	@python3 tests/prolog/quick_files.py ./$(BIN)
	@python3 tests/prolog/terminal.py ./$(BIN)

# What belongs to the whole process is changed in an embedded engine only if its host allows it.
test-prolog: test-embedding-process

# What later queries of a session see of the terms of earlier ones.
.PHONY: test-prolog-queries
test-prolog: test-prolog-queries
test-prolog-queries: $(BIN)
	@python3 tests/prolog/queries.py ./$(BIN)

# The same terms, and other goals, with every request for memory refused in turn.
PROLOG_REFUSAL_TEST := runtime/test_prolog_refusal-$(BUILD_OBJ_TAG)$(if $(filter 1,$(ENABLE_RUNTIME_STATS)),-runtime-stats,)
.PHONY: test-prolog-refusal
SUITE_CORRECTNESS_GATES += test-prolog-refusal
test-prolog-refusal: $(PROLOG_REFUSAL_TEST)
	@$(call cetta_exec,./$(PROLOG_REFUSAL_TEST)) tests/prolog/assignment.pl .
	@$(call cetta_exec,./$(PROLOG_REFUSAL_TEST)) tests/prolog/assignment_late.pl .
	@CETTA_PREPARED_PURE_NATIVE=eager $(call cetta_exec,./$(PROLOG_REFUSAL_TEST)) \
		tests/prolog/assignment.pl . "case(closed_result)."
	@$(call cetta_exec,./$(PROLOG_REFUSAL_TEST)) tests/prolog/refused.pl .
	@CETTA_PREPARED_PURE_NATIVE=eager $(call cetta_exec,./$(PROLOG_REFUSAL_TEST)) \
		tests/prolog/refused.pl . "case(called_numbers)." "case(called_lists)." "case(called_shared)." \
		"case(called_pair)." "case(called_grammar)."
$(PROLOG_REFUSAL_TEST): tests/prolog/refusal.c $(FALLBACK_EVAL_TEST_LINK_OBJ) $(BRIDGE_DEPS) $(BUILD_CONFIG_HEADER)
	$(CC) $(CPPFLAGS) $(CFLAGS) -o $@ $< $(FALLBACK_EVAL_TEST_LINK_OBJ) $(BRIDGE_DEPS) \
		$(LDFLAGS) -rdynamic -Wl,--wrap=arena_try_reserve,--wrap=malloc,--wrap=calloc,--wrap=realloc

# The shared store with contents that are replaced, and marks on cycles.
REPLACED_BINDINGS_TEST := runtime/test_replaced_bindings-$(BUILD_OBJ_TAG)$(if $(filter 1,$(ENABLE_RUNTIME_STATS)),-runtime-stats,)
.PHONY: test-replaced-bindings
SUITE_CORRECTNESS_GATES += test-replaced-bindings
test-replaced-bindings: $(REPLACED_BINDINGS_TEST)
	@$(call cetta_exec,./$(REPLACED_BINDINGS_TEST))
$(REPLACED_BINDINGS_TEST): tests/test_replaced_bindings.c $(FALLBACK_EVAL_TEST_LINK_OBJ) $(BRIDGE_DEPS) $(BUILD_CONFIG_HEADER)
	$(CC) $(CPPFLAGS) $(CFLAGS) -o $@ $< $(FALLBACK_EVAL_TEST_LINK_OBJ) $(BRIDGE_DEPS) $(LDFLAGS)

# Raw comparisons against a trusted Logtalk checkout. Report both
# profiles even when the first has differences.
PROLOG_LOGTALK_TESTS ?=
PROLOG_LOGTALK_OBSERVER := runtime/test_prolog_logtalk-$(BUILD_OBJ_TAG)$(if $(filter 1,$(ENABLE_RUNTIME_STATS)),-runtime-stats,)
$(PROLOG_LOGTALK_OBSERVER): tests/prolog/logtalk_observer.c $(FALLBACK_EVAL_TEST_LINK_OBJ) $(BRIDGE_DEPS) $(BUILD_CONFIG_HEADER)
	$(CC) $(CPPFLAGS) $(CFLAGS) -o $@ $< $(FALLBACK_EVAL_TEST_LINK_OBJ) $(BRIDGE_DEPS) $(LDFLAGS)
.PHONY: test-prolog-logtalk
test-prolog-logtalk: $(BIN) $(PROLOG_LOGTALK_OBSERVER)
	@test -n "$(PROLOG_LOGTALK_TESTS)" || \
		{ echo 'set PROLOG_LOGTALK_TESTS to the tests/prolog directory of Logtalk'; exit 1; }
	@rc=0; for profile in iso iso-strict; do \
		python3 tests/prolog/logtalk.py ./$(BIN) "$(PROLOG_LOGTALK_TESTS)" \
			--observer ./$(PROLOG_LOGTALK_OBSERVER) --profile "$$profile" || rc=1; \
	done; exit $$rc

# SWI-Prolog's own tests, and random programs, against an installed swipl.
PROLOG_UPSTREAM_TESTS ?=
PROLOG_SWI_TESTS ?=
PROLOG_SWI_FIXED_TESTS ?=
.PHONY: test-prolog-upstream test-prolog-suites test-prolog-random
test-prolog-upstream: $(BIN)
	@test -n "$(PROLOG_UPSTREAM_TESTS)" || \
		{ echo 'set PROLOG_UPSTREAM_TESTS to a directory written by tests/prolog/upstream/extract.pl'; exit 1; }
	@python3 tests/prolog/upstream.py ./$(BIN) "$(PROLOG_UPSTREAM_TESTS)" --strict --fresh
test-prolog-suites: $(BIN)
	@test -n "$(PROLOG_SWI_TESTS)" || \
		{ echo 'set PROLOG_SWI_TESTS to the tests directory of swipl-devel'; exit 1; }
	@python3 tests/prolog/suites.py ./$(BIN) "$(PROLOG_SWI_TESTS)" \
		$(if $(PROLOG_SWI_FIXED_TESTS),--fixed-tests "$(PROLOG_SWI_FIXED_TESTS)")
	@python3 tests/prolog/driver.py ./$(BIN) "$(PROLOG_SWI_TESTS)"
# What the installed SWI-Prolog has: its names, and each predicate with one table of arguments
.PHONY: test-prolog-names
test-prolog-names: $(BIN)
	@python3 tests/prolog/coverage.py ./$(BIN)
	@python3 tests/prolog/argument_table.py ./$(BIN)
test-prolog-random: $(BIN)
	@python3 tests/prolog/random_assignment.py ./$(BIN) --hidden
	@python3 tests/prolog/random_occurs.py ./$(BIN)
	@python3 tests/prolog/random_well_founded.py ./$(BIN)
	@python3 tests/prolog/random_best_paths.py ./$(BIN)
	@for seed in 1 2 3 4; do \
		$(call cetta_exec,./$(BIN)) --lang prolog --profile swi --query "( run($$seed, 500), halt ; halt(1) )." \
			tests/prolog/random_captured_reads.pl || exit 1; \
	done
	@python3 tests/prolog/random_constraints.py ./$(BIN)
	@python3 tests/prolog/random_linear_programs.py ./$(BIN)
	@python3 tests/prolog/random_boolean_formulas.py ./$(BIN)

.PHONY: test-prolog-memory
test-prolog: test-prolog-memory
test-prolog-memory: $(BIN)
	@python3 tests/prolog/memory.py ./$(BIN) $(if $(filter 1,$(ENABLE_SANITIZERS)),--answers-only)

.PHONY: test-prolog-reference
test-prolog-reference: $(BIN)
	@python3 tests/prolog/reference.py ./$(BIN) "$(METTAPEDIA_LEAN_CHECKOUT)"
	@python3 tests/prolog/translation_keys.py --swipl
	@python3 tests/prolog/cleanup.py ./$(BIN)
	@python3 tests/prolog/entry.py ./$(BIN) --swipl swipl
	@python3 tests/prolog/redefinition.py ./$(BIN) --swipl swipl
	@python3 tests/prolog/queries.py ./$(BIN) --swipl swipl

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
PROLOG_PETTA_COMMITTED ?= 0
PROLOG_PETTA_INPUT = $(if $(filter 1,$(PROLOG_PETTA_COMMITTED)),--committed)
# The time limits of the corpus fit PeTTa on SWI-Prolog and an idle machine.
# A program of the comparison may take this many times as long.
PROLOG_PETTA_PATIENCE ?= 10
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
	@PYTHONDONTWRITEBYTECODE=1 python3 tests/prolog/petta_examples.py $(PROLOG_PETTA_INPUT) \
		--petta-dir "$(PETTA_CORPUS_ROOT)" --native "$(PROLOG_PETTA_CANDIDATE)" \
		--foreign "$<" --out "$(PROLOG_PETTA_RESULTS)"
ifeq ($(PROLOG_PETTA_TIMING),1)
	@PYTHONDONTWRITEBYTECODE=1 python3 benchmarks/prolog/petta.py \
		--petta-dir "$(PETTA_CORPUS_ROOT)" --native "$(PROLOG_PETTA_CANDIDATE)" \
		--foreign "$(CONFIG_BIN)" --calls "$(PROLOG_PETTA_RESULTS)/calls.json"
test-prolog-petta-compare: $(CONFIG_BIN)
endif
endif

.PHONY: bench-prolog-grammar-scans
bench-prolog-grammar-scans: $(BIN) benchmarks/prolog/grammar_scans.metta
	@$(CETTA_BIN_INVOKE) --lang he --profile extended --no-results benchmarks/prolog/grammar_scans.metta \
		"$$(realpath $(BIN))"

.PHONY: bench-prolog-ordered-import bench-prolog-import-growth
PROLOG_PROVER_PETTA ?= $(PETTA_CORPUS_ROOT)
PROLOG_IMPORT_PARTS ?= 0
bench-prolog-import-growth: PROLOG_IMPORT_PARTS = 0 1 2 3 4 5 6 7
bench-prolog-import-growth: bench-prolog-ordered-import
bench-prolog-ordered-import: $(BIN) benchmarks/prolog/ordered_import.metta \
		benchmarks/prolog/import_count.metta benchmarks/prolog/import_rows.metta
	@set -eu; \
	test -f "$(PROLOG_PETTA_BC)/lib_0.metta" && test -f "$(PROLOG_PROVER_PETTA)/src/main.pl" || \
		{ echo 'set PROLOG_PETTA_BC and PROLOG_PROVER_PETTA to the prover and PeTTa directories'; exit 1; }; \
	dir=$$(mktemp -d runtime/prolog-import.XXXXXXXX); \
	trap 'rm -f -- "$$dir/input.metta" "$$dir/count.metta" "$$dir/rows.metta"; rmdir "$$dir"' EXIT; \
	cp benchmarks/prolog/import_count.metta "$$dir/count.metta"; \
	cp benchmarks/prolog/import_rows.metta "$$dir/rows.metta"; \
	test -n "$(strip $(PROLOG_IMPORT_PARTS))"; \
	for part in $(PROLOG_IMPORT_PARTS); do \
		cp "$(PROLOG_PETTA_BC)/lib_$$part.metta" "$$dir/input.metta"; \
		$(CETTA_BIN_INVOKE) --lang he --profile extended --no-results benchmarks/prolog/ordered_import.metta \
			"$$(realpath $(BIN))" "$$(realpath "$(PROLOG_PROVER_PETTA)")" "$$(realpath "$$dir")"; \
	done

.PHONY: bench-prolog-retained-lists bench-prolog-retained-collections bench-prolog-list-memory bench-prolog-list-layouts
PROLOG_LIST_SIZE ?= 100000
PROLOG_LIST_KINDS ?= answers bytes symbols range stored
PROLOG_COLLECTIONS ?= 32
.PHONY: bench-prolog-variable-reads
bench-prolog-variable-reads: $(BIN) benchmarks/prolog/variable_reads.metta
	@echo "sample kind size variables cpu_s_for_32_reads"
	@for kind in open alias closed; do \
		$(CETTA_BIN_INVOKE) --lang he --profile he --no-results \
			benchmarks/prolog/variable_reads.metta "$(PROLOG_LIST_SIZE)" "$$kind" || exit 1; done

bench-prolog-retained-collections: $(BIN) benchmarks/prolog/retained_collections.metta
	@echo "held size collections before_bytes after_bytes released_bytes collect_cpu_s"
	@$(CETTA_BIN_INVOKE) --lang he --profile he --no-results \
		benchmarks/prolog/retained_collections.metta "$(PROLOG_LIST_SIZE)" "$(PROLOG_COLLECTIONS)"

bench-prolog-retained-lists: $(BIN) benchmarks/prolog/retained_lists.metta
	@echo "sample kind count start_bytes retained_bytes built_bytes kept_bytes build_cpu_s read_cpu_s"
	@for kind in $(PROLOG_LIST_KINDS); do \
		$(CETTA_BIN_INVOKE) --lang he --profile he --no-results \
			benchmarks/prolog/retained_lists.metta "$(PROLOG_LIST_SIZE)" "$$kind" || exit 1; done

PROLOG_LIST_RESULTS ?= runtime/prolog-list-memory.json
bench-prolog-list-memory: $(BIN)
	@python3 -B benchmarks/prolog/list_memory.py --native "$(BIN)" --out "$(PROLOG_LIST_RESULTS)" $(PROLOG_LIST_ARGS)

runtime/bench-prolog-list-layouts: benchmarks/prolog/list_layouts.c src/prepared_pure_native.h
	@mkdir -p runtime
	$(CC) $(CPPFLAGS) $(CFLAGS) -o $@ $<
bench-prolog-list-layouts: runtime/bench-prolog-list-layouts
	@echo "shape count payload_bytes build_cpu_ms check_cpu_ms sum"
	@for shape in expression pair block; do ./runtime/bench-prolog-list-layouts "$$shape" 1000000 || exit 1; done

.PHONY: bench-prolog-petta-reader
bench-prolog-petta-reader: $(CONFIG_BIN) petta-corpus-root
	@PYTHONDONTWRITEBYTECODE=1 python3 benchmarks/prolog/reader.py $(PROLOG_PETTA_INPUT) \
		--petta-dir "$(PETTA_CORPUS_ROOT)" --native "$(CONFIG_BIN)" --out "$(PROLOG_PETTA_RESULTS)"

.PHONY: bench-prolog-prover-reader
bench-prolog-prover-reader: $(CONFIG_BIN) petta-corpus-root
	@test -n "$(strip $(PROLOG_PETTA_BC))" || \
		{ echo 'set PROLOG_PETTA_BC to ai-mathematician/phase2/bc'; exit 1; }
	@python3 -B benchmarks/prolog/petta_reader.py --native "$(CONFIG_BIN)" \
		--petta-dir "$(PETTA_CORPUS_ROOT)" --bc-dir "$(PROLOG_PETTA_BC)" \
		--out "$(PROLOG_PETTA_RESULTS)/reader.json" $(PROLOG_PETTA_READER_ARGS)

.PHONY: probe-prolog-petta-coverage
probe-prolog-petta-coverage: petta-corpus-root
	@PYTHONDONTWRITEBYTECODE=1 python3 tests/prolog/petta_coverage.py $(PROLOG_PETTA_INPUT) \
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
	@PYTHONDONTWRITEBYTECODE=1 python3 tests/prolog/petta_coverage.py $(PROLOG_PETTA_INPUT) \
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
	@PYTHONDONTWRITEBYTECODE=1 python3 tests/prolog/petta_programs.py $(PROLOG_PETTA_INPUT) --upstream \
		--petta-dir "$(PETTA_CORPUS_ROOT)" --out "$(PROLOG_PETTA_RESULTS)/upstream" \
		--native "$(CONFIG_BIN)" --patience "$(PROLOG_PETTA_PATIENCE)"

prolog-petta-programs: $(CONFIG_BIN) petta-corpus-root
	@PYTHONDONTWRITEBYTECODE=1 python3 tests/prolog/petta_programs.py $(PROLOG_PETTA_INPUT) \
		--petta-dir "$(PETTA_CORPUS_ROOT)" --out "$(PROLOG_PETTA_RESULTS)/programs" \
		--native "$(CONFIG_BIN)" --patience "$(PROLOG_PETTA_PATIENCE)"
endif

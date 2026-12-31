# Both front doors link the same GSLT reader, Transform solver and OSLF
# checker. The independent archive also carries the shared object files.
OSLF_DIR = runtime/oslf-build/$(BUILD_OBJ_TAG)
SRC += native/oslf/cetta_module.c
OSLF_SOURCES = native/oslf/presentation.c native/oslf/check.c native/oslf/cli.c \
	native/oslf/evidence.c native/oslf/protocol.c native/oslf/vocabulary.c
OSLF_OBJ = $(patsubst %.c,$(OSLF_DIR)/%.o,$(OSLF_SOURCES))
OSLF_LIB = $(OSLF_DIR)/liboslf.a
OSLF_INCLUDES = $(GSLT_MODULE_INCLUDES) -Inative/tcalc -I$(OSLF_DIR)

$(OSLF_DIR)/language.h: native/oslf/Logic.module native/gslt/embed.py native/oslf/build.mk
	@mkdir -p $(@D)
	python3 -B native/gslt/embed.py logic_module=$< >$@.new && mv $@.new $@

$(OSLF_DIR)/native/oslf/presentation.o: $(OSLF_DIR)/language.h
$(OSLF_OBJ): $(OSLF_DIR)/%.o: %.c native/oslf/build.mk | $(if $(filter 1,$(CESTA_BUILD)),$(CESTA))
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(OSLF_INCLUDES) -ffunction-sections -fdata-sections -MMD -MP -c $< -o $@
-include $(OSLF_OBJ:.o=.d)

$(OSLF_LIB): $(OSLF_OBJ)
runtime/liboslf.a: $(OSLF_OBJ) $(GSLT_MODULE_OBJ) $(call tcalc_whole,plain)
$(OSLF_LIB) runtime/liboslf.a:
	$(AR) rcs $@.new $(filter %.o,$^) && mv $@.new $@

# Every host entry point calls the checker. Replacement-object links
# use OBJ directly, while stage zero has its own objects and takes the
# bridge prerequisites. The ordinary host link takes each input once.
OBJ += $(OSLF_LIB) $(GSLT_MODULE_LIB)
BRIDGE_DEPS += $(OSLF_LIB) $(GSLT_MODULE_LIB)
SUITE_CORRECTNESS_GATES += test-oslf test-oslf-questions
.PHONY: oslf bench-oslf bench-oslf-reader test-oslf test-oslf-client test-oslf-corpus test-oslf-host test-oslf-sanitized
oslf: runtime/oslf
bench-oslf: $(BIN) runtime/oslf benchmarks/oslf/evidence_scale.metta
	@$(BIN) --no-results --lang petta benchmarks/oslf/evidence_scale.metta runtime/oslf $(OSLF_BENCH_ARGS)
bench-oslf-reader: $(BIN) runtime/oslf benchmarks/oslf/modules.metta
	@$(BIN) --no-results --lang petta benchmarks/oslf/modules.metta runtime/oslf

runtime/oslf: native/oslf/main.c native/oslf/oslf.h runtime/liboslf.a
	$(CC) $(CFLAGS) $< runtime/liboslf.a -Wl,--gc-sections -o $@

$(OSLF_DIR)/predicate-roundtrip: tests/oslf/roundtrip.c native/oslf/oslf.h runtime/liboslf.a
	$(CC) $(TCALC_TEST_CFLAGS) -Inative/oslf $< runtime/liboslf.a -Wl,--gc-sections -o $@

.PHONY: test-oslf-vocabulary test-oslf-applications oslf-roundtrip
test-oslf-vocabulary: $(BIN) $(OSLF_DIR)/predicate-roundtrip tests/gslt/agreement.metta tests/gslt/declarations.metta test-oslf-applications
	@set -e -o pipefail; $(GSLT_AGREEMENT) | $(OSLF_DIR)/predicate-roundtrip
OSLF_TEST_LIBRARY = $(OSLF_CALLERS) tests/tcalc/modules/gslt tests/tcalc/modules/oslf native/tcalc/reference \
	$(wildcard $(TCALC_GSLT_SOURCE)/module $(TCALC_GSLT_SOURCE)/examples)
test-oslf-applications: $(BIN) $(OSLF_DIR)/predicate-roundtrip tests/gslt/linked.metta tests/gslt/declarations.metta check-oslf-callers
	@set -e -o pipefail; { \
		$(BIN) --no-results --lang petta tests/gslt/linked.metta; \
		find $(GSLT_MODULE_PAGES) $(OSLF_CALLERS)/Callers.module -name '*.module' -type f -print0 \
		  | LC_ALL=C sort -z | xargs -0 -r -n 12 $(BIN) --no-results --lang petta tests/gslt/linked.metta \
			    $(foreach d,$(OSLF_TEST_LIBRARY),--library "$(d)"); \
	} | $(OSLF_DIR)/predicate-roundtrip $(foreach d,$(OSLF_TEST_LIBRARY),"$(d)")
oslf-roundtrip: $(OSLF_DIR)/predicate-roundtrip
	$<

$(OSLF_DIR)/client: tests/oslf/client.c native/oslf/oslf.h runtime/liboslf.a
	$(CC) $(TCALC_TEST_CFLAGS) -Inative/oslf $< runtime/liboslf.a \
		-Wl,--gc-sections -Wl,--wrap=pthread_create -o $@

OSLF_EVIDENCE_INCLUDES = native/mam/cetta_mam_postings.h native/mam/cetta_mam_row_index.h \
	native/oslf/dependencies.inc native/mam/cetta_mam_slot_order.h \
	native/mam/cetta_mam_compact_index.h native/mam/cetta_mam_bucket10.h \
	native/oslf/evidence.h native/oslf/evidence_io.h native/oslf/order.inc \
	native/oslf/key_order.inc native/oslf/parallel_domains.inc native/oslf/parallel_order.inc
$(OSLF_DIR)/evidence-alloc: tests/oslf/evidence_alloc.c native/oslf/evidence.c \
		$(OSLF_EVIDENCE_INCLUDES) runtime/liboslf.a
	$(CC) $(TCALC_TEST_CFLAGS) $(OSLF_INCLUDES) $< runtime/liboslf.a -Wl,--gc-sections -o $@

$(OSLF_DIR)/evidence-parallel: tests/oslf/evidence_parallel.c native/oslf/evidence.h \
		native/tcalc/tcalc_pool.h native/tcalc/tcalc_binder.h native/tcalc/tcalc_syntax.h runtime/liboslf.a
	$(CC) $(TCALC_TEST_CFLAGS) -Inative/oslf -Inative/tcalc $< runtime/liboslf.a \
		-Wl,--gc-sections -Wl,--wrap=tc_explore -Wl,--wrap=pthread_create -o $@

$(OSLF_DIR)/evidence-planner: tests/oslf/evidence_planner.c native/oslf/evidence.h \
		native/tcalc/tcalc_pool.h native/tcalc/tcalc_cli.h native/tcalc/tcalc_syntax.h runtime/liboslf.a
	$(CC) $(TCALC_TEST_CFLAGS) -Inative/oslf -Inative/tcalc $< runtime/liboslf.a \
		-Wl,--gc-sections -Wl,--wrap=tc_read_program -o $@

test-oslf-client: $(OSLF_DIR)/client $(OSLF_DIR)/evidence-alloc $(OSLF_DIR)/evidence-parallel \
		$(OSLF_DIR)/evidence-planner
	$<
	$(OSLF_DIR)/evidence-alloc
	$(OSLF_DIR)/evidence-parallel
	$(OSLF_DIR)/evidence-planner

include examples/oslf/Callers.mk
OSLF_INDEXED_FIXTURES = $(if $(wildcard $(TCALC_GSLT_SOURCE)/module/IndexedSearchTreeFold.module),$(TCALC_GSLT_SOURCE),none)
OSLF_WORLD_FIXTURES = $(if $(wildcard $(TCALC_OSLF_SOURCE)/world/WorldModel.module),$(TCALC_OSLF_SOURCE),none)
# A test client may use MeTTa even when the program under test is the
# standalone binary. Neither library depends on this client.
define oslf_questions
	@set -e; dir=$$(mktemp -d runtime/oslf-questions.XXXXXX); trap 'rm -rf "$$dir"' EXIT; \
	$(BIN) --no-results --lang petta tests/oslf/questions.metta "$(1)" $(2) "$$dir" \
		"$(OSLF_INDEXED_FIXTURES)" "$(OSLF_WORLD_FIXTURES)"
endef

.PHONY: test-oslf-questions test-oslf-declarations test-oslf-matrix
test-oslf-questions: $(BIN) runtime/oslf
	$(call oslf_questions,runtime/oslf,standalone)
	$(call oslf_questions,$(abspath $(BIN)),host)

test-oslf-matrix: $(BIN) runtime/oslf
	$(BIN) --no-results --lang petta tests/oslf/matrix.metta runtime/oslf "$(abspath $(BIN))" "$(TCALC_OSLF_SOURCE)"

test-oslf-declarations: $(BIN) runtime/oslf $(GSLT_MODULE_DIR)/projections
	@set -e; dir=$$(mktemp -d runtime/oslf-entries.XXXXXX); trap 'rm -rf "$$dir"' EXIT; \
	$(BIN) --no-results --lang petta tests/oslf/authored.metta runtime/oslf "$$dir" \
		$(GSLT_MODULE_DIR)/projections "$(OSLF_INDEXED_FIXTURES)"

test-oslf: runtime/oslf $(CESTA) test-oslf-client test-gslt-syntax check-oslf-callers
	python3 -B tests/oslf/check.py $< $(CESTA)
	python3 -B tests/oslf/laws.py $<
	python3 -B tests/oslf/small_languages.py $<
	python3 -B tests/oslf/interpretations.py $<
	python3 -B tests/oslf/indexed.py $<
	python3 -B tests/oslf/layers.py $<
	python3 -B tests/oslf/consensus.py $<
	python3 -B tests/oslf/proof.py $<
	python3 -B tests/oslf/predicates.py $<
	python3 -B tests/oslf/labels.py $<
	python3 -B tests/oslf/invariants.py $<
	python3 -B tests/oslf/spatial.py $<
	python3 -B tests/oslf/spatial_kinds.py $<
	python3 -B tests/oslf/readings.py $<
	python3 -B tests/oslf/providers.py $<
	python3 -B tests/oslf/parallel.py $<
	python3 -B tests/oslf/structural.py $<
	python3 -B tests/oslf/evidence.py $<
	@if test -d "$(TCALC_OSLF_SOURCE)"; then \
		python3 -B tests/oslf/corpus.py $< "$(TCALC_OSLF_SOURCE)" --require-settled; \
	else echo "SKIP published OSLF tables, set METTAPEDIA_LEAN_ROOT to the Lean project"; fi

test-oslf-corpus: runtime/oslf $(TCALC_TEST_DIR)/tcalc_main test-oslf-matrix
	python3 -B tests/oslf/corpus.py $< "$(TCALC_OSLF_SOURCE)" --require-settled
	python3 -B tests/oslf/proof.py $<
	python3 -B tests/oslf/replay.py $< $(TCALC_TEST_DIR)/tcalc_main "$(TCALC_OSLF_SOURCE)"
	python3 -B tests/oslf/structural.py $< --corpus "$(TCALC_OSLF_SOURCE)" --runner $(TCALC_TEST_DIR)/tcalc_main
	python3 -B tests/oslf/vocabulary.py $< "$(TCALC_OSLF_SOURCE)"

.PHONY: test-oslf-compiler
test-oslf-compiler: $(BIN) tests/oslf/compiled.metta
	@$(BIN) --no-results --lang petta tests/oslf/compiled.metta
	@$(BIN) --no-results --lang petta tools/compile_module.metta $(OSLF_DIR)/deliveries.tcalc \
		examples/oslf/Deliveries.module Mail --outcomes examples/oslf/Deliveries.term 3

test-oslf-host: $(BIN) $(CESTA) test-oslf-compiler check-oslf-policy test-gslt-reader test-gslt-observations \
		test-oslf-questions test-oslf-declarations test-oslf-matrix
	python3 -B tests/oslf/check.py $< $(CESTA) --host
	python3 -B tests/oslf/laws.py $< --host
	python3 -B tests/oslf/small_languages.py $< --host
	python3 -B tests/oslf/interpretations.py $< --host
	python3 -B tests/oslf/indexed.py $< --host
	python3 -B tests/oslf/layers.py $< --host
	python3 -B tests/oslf/proof.py $< --host
	python3 -B tests/oslf/consensus.py $< --host --relay $<
	python3 -B tests/oslf/relay.py $<
	python3 -B tests/oslf/predicates.py $< --host
	python3 -B tests/oslf/labels.py $< --host
	python3 -B tests/oslf/invariants.py $< --host
	python3 -B tests/oslf/spatial.py $< --host
	python3 -B tests/oslf/spatial_kinds.py $< --host
	python3 -B tests/oslf/readings.py $< --host
	python3 -B tests/oslf/providers.py $< --host
	python3 -B tests/oslf/parallel.py $< --host
	python3 -B tests/oslf/structural.py $< --host
	python3 -B tests/oslf/evidence.py $< --host --relay $<
	python3 -B tests/oslf/corpus.py $< "$(TCALC_OSLF_SOURCE)" --host --require-settled
	python3 -B tests/oslf/structural.py $< --host --corpus "$(TCALC_OSLF_SOURCE)"
	python3 -B tests/oslf/vocabulary.py $< "$(TCALC_OSLF_SOURCE)" --host

runtime/oslf-sanitized: native/oslf/main.c $(OSLF_SOURCES) $(GSLT_MODULE_SOURCES) native/oslf/internal.h native/oslf/oslf.h src/utf8.h native/open_memstream_v1.h \
		$(OSLF_EVIDENCE_INCLUDES) \
		native/gslt/imports.inc native/gslt/inquiries.inc native/gslt/exports.inc native/gslt/replacements.inc native/gslt/notation.inc \
		native/gslt/laws.inc native/gslt/constructors.inc native/gslt/clauses.inc native/gslt/priorities.inc \
		native/gslt/indexed.inc native/gslt/schemes.inc native/gslt/actuals.inc native/gslt/sections.inc \
		native/gslt/inferred_scope.inc native/gslt/handed.inc native/gslt/absence.inc native/gslt/data_replies.inc \
		native/gslt/strategy.inc native/gslt/strategy_words.inc native/gslt/term_notation.inc native/gslt/step_graph.inc \
		native/gslt/indexed_exports.inc native/gslt/conversion.inc native/gslt/fold.inc \
		native/gslt/context_lines.inc native/gslt/layers.inc native/gslt/abstraction.inc \
		native/oslf/fibres.inc native/oslf/sentences.inc native/oslf/words.inc \
		native/oslf/process.inc native/oslf/spatial.inc native/oslf/definitions.inc native/oslf/query.inc \
		native/oslf/conversions.inc native/oslf/authored.inc native/oslf/models.inc native/oslf/values.inc native/oslf/memo.inc \
		native/oslf/proof.inc native/oslf/verify.inc native/oslf/sessions.inc native/oslf/trees.inc \
		native/oslf/allocation.inc native/gslt/binding.inc native/gslt/reservation.inc native/oslf/tables.inc native/oslf/invariant.inc native/oslf/predicates.inc \
		native/gslt/judgments.inc native/gslt/collection_rules.inc native/gslt/guards.inc native/gslt/sites.inc native/gslt/lowering.h native/oslf/observed_judgments.inc \
		native/oslf/modal.inc native/oslf/predecessors.inc native/oslf/reachability.inc native/oslf/progress.inc native/oslf/fixed_cache.inc \
		$(OSLF_DIR)/language.h $(GSLT_MODULE_DIR)/module_grammar.h $(GSLT_MODULE_DIR)/structural.h $(GSLT_MODULE_DIR)/token_rules.h \
		native/gslt/source.h native/gslt/presentation.h native/gslt/parse.h native/gslt/value.h native/gslt/endpoints.inc native/gslt/formation.inc \
		native/gslt/gslt.h $(call tcalc_whole,sanitized)
	$(CC) $(TCALC_SANITIZE_CFLAGS) $(OSLF_INCLUDES) -ffunction-sections -fdata-sections \
		$(filter %.c %.o,$^) -Wl,--gc-sections -o $@

test-oslf-sanitized: runtime/oslf-sanitized $(CESTA) $(BIN)
	python3 -B tests/oslf/check.py $< $(CESTA)
	python3 -B tests/oslf/laws.py $<
	python3 -B tests/oslf/small_languages.py $<
	$(call oslf_questions,$<,standalone)
	python3 -B tests/oslf/interpretations.py $<
	python3 -B tests/oslf/indexed.py $<
	python3 -B tests/oslf/layers.py $<
	python3 -B tests/oslf/proof.py $<
	python3 -B tests/oslf/consensus.py $<
	python3 -B tests/oslf/predicates.py $<
	python3 -B tests/oslf/labels.py $<
	python3 -B tests/oslf/invariants.py $<
	python3 -B tests/oslf/spatial.py $<
	python3 -B tests/oslf/spatial_kinds.py $<
	python3 -B tests/oslf/readings.py $<
	python3 -B tests/oslf/providers.py $<
	python3 -B tests/oslf/parallel.py $<
	python3 -B tests/oslf/structural.py $<
	python3 -B tests/oslf/evidence.py $<

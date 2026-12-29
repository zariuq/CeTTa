# The standalone reader and checker share the host's Transform solver. Neither
# installation nor querying involves a MeTTa evaluator or a second grammar.
OSLF_DIR = runtime/oslf-build/$(BUILD_OBJ_TAG)
OSLF_CESTA = $(addprefix $(CESTA_SOURCE)/src/,base.c digest.c atom.c grammar.c dfa.c forest.c lr.c scope.c tree.c)
OSLF_SOURCES = native/oslf/presentation.c native/oslf/check.c native/oslf/cli.c \
	native/oslf/evidence.c native/oslf/quorum.c \
	native/oslf/protocol.c native/oslf/vocabulary.c $(OSLF_CESTA)
OSLF_OBJ = $(patsubst %.c,$(OSLF_DIR)/%.o,$(OSLF_SOURCES))
OSLF_LIB = $(OSLF_DIR)/liboslf.a
OSLF_INCLUDES = -I$(CESTA_SOURCE)/src -Inative/tcalc -I$(OSLF_DIR)

$(OSLF_DIR)/language.h: langdef/parsers/module_v1.cf native/oslf/Logic.module native/oslf/Structural.module native/oslf/quorum.metta native/oslf/embed.py
	@mkdir -p $(@D)
	python3 native/oslf/embed.py $(filter %.cf %.module %.metta,$^) >$@

$(OSLF_DIR)/native/oslf/presentation.o $(OSLF_DIR)/native/oslf/quorum.o: $(OSLF_DIR)/language.h
# Compile Cesta's reader with the optimization level used by its own tool.
$(filter $(OSLF_DIR)/$(CESTA_SOURCE)/%,$(OSLF_OBJ)): private CFLAGS := $(subst -O3,-O2,$(CFLAGS))
$(OSLF_OBJ): $(OSLF_DIR)/%.o: %.c native/oslf/build.mk | $(if $(filter 1,$(CESTA_BUILD)),$(CESTA))
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(OSLF_INCLUDES) -ffunction-sections -fdata-sections -MMD -MP -c $< -o $@
-include $(OSLF_OBJ:.o=.d)

# The host gets Transform from its own build. The independent archive
# includes the same sources compiled for the standalone reader.
$(OSLF_LIB): $(OSLF_OBJ)
runtime/liboslf.a: $(OSLF_OBJ) $(call tcalc_whole,plain)
$(OSLF_LIB) runtime/liboslf.a:
	$(AR) rcs $@.new $(filter %.o,$^) && mv $@.new $@

# The bootstrap parser compiler also links the host entry point.
# An archive lets each consumer pull only the objects it uses.
BRIDGE_DEPS += $(OSLF_LIB)
test-all: test-oslf
.PHONY: oslf test-oslf test-oslf-client test-oslf-corpus test-oslf-host test-oslf-sanitized
oslf: runtime/oslf
runtime/oslf: native/oslf/main.c native/oslf/oslf.h runtime/liboslf.a
	$(CC) $(CFLAGS) $< runtime/liboslf.a -Wl,--gc-sections -o $@

$(OSLF_DIR)/client: tests/oslf/client.c native/oslf/oslf.h runtime/liboslf.a
	$(CC) $(TCALC_TEST_CFLAGS) -Inative/oslf $< runtime/liboslf.a \
		-Wl,--gc-sections -Wl,--wrap=pthread_create -o $@

OSLF_EVIDENCE_INCLUDES = native/mam/cetta_mam_postings.h native/mam/cetta_mam_row_index.h \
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

test-oslf-client: $(OSLF_DIR)/client $(OSLF_DIR)/evidence-alloc $(OSLF_DIR)/evidence-parallel
	$<
	$(OSLF_DIR)/evidence-alloc
	$(OSLF_DIR)/evidence-parallel

test-oslf: runtime/oslf $(CESTA) test-oslf-client
	python3 -B tests/oslf/check.py $< $(CESTA)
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

test-oslf-corpus: runtime/oslf $(TCALC_TEST_DIR)/tcalc_main
	python3 -B tests/oslf/corpus.py $< "$(TCALC_OSLF_SOURCE)" --require-settled
	python3 -B tests/oslf/replay.py $< $(TCALC_TEST_DIR)/tcalc_main "$(TCALC_OSLF_SOURCE)"
	python3 -B tests/oslf/structural.py $< --corpus "$(TCALC_OSLF_SOURCE)" --runner $(TCALC_TEST_DIR)/tcalc_main
	python3 -B tests/oslf/vocabulary.py $< "$(TCALC_OSLF_SOURCE)"

test-oslf-host: $(BIN) $(CESTA)
	python3 -B tests/oslf/check.py $< $(CESTA) --host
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

runtime/oslf-sanitized: native/oslf/main.c $(OSLF_SOURCES) native/oslf/internal.h native/oslf/oslf.h \
		$(OSLF_EVIDENCE_INCLUDES) \
		native/oslf/imports.inc native/oslf/laws.inc native/oslf/process.inc native/oslf/spatial.inc native/oslf/definitions.inc \
		native/oslf/allocation.inc native/oslf/tables.inc native/oslf/invariant.inc native/oslf/predicates.inc \
		native/oslf/modal.inc native/oslf/predecessors.inc \
		$(OSLF_DIR)/language.h $(call tcalc_whole,sanitized)
	$(CC) $(TCALC_SANITIZE_CFLAGS) $(OSLF_INCLUDES) -ffunction-sections -fdata-sections \
		$(filter %.c %.o,$^) -Wl,--gc-sections -o $@

test-oslf-sanitized: runtime/oslf-sanitized $(CESTA)
	python3 -B tests/oslf/check.py $< $(CESTA)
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

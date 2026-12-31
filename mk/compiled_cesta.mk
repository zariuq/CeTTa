# Compile a scoped program once. Both the text and the linked image come
# from the same admitted t-ISA program. The portable C bootstrap is separate.
WORD_HOST ?= $(BIN)
WORD_DIR := runtime/words
WORD_MACHINE := native/tcalc/tisa
WORD_CC = $(CESTA_BOOTSTRAP_CC)
WORD_CFLAGS = -std=c11 -O2 -g -Wall -Wextra -Wpedantic -Werror -ffunction-sections -fdata-sections \
	-I$(WORD_MACHINE) -I$(WORD_MACHINE)/text -Inative/tcalc -Inative/tcalc/words -Isrc -I$(CESTA_SOURCE)/src \
	-Iexperiments/gslt2parse_foundation/native -Inative/gslt/lexical -I$(WORD_DIR)
WORD_RUN = $(abspath $(WORD_HOST)) --quiet --no-results --lang petta
WORD_KERNEL = $(WORD_DIR)/Kernel.parser
WORD_LOWER = $(WORD_DIR)/lower-words
LEX_DIR = native/gslt/lexical
LEX_MACHINE = experiments/gslt2parse_foundation/native/regular_span_dfa_v1.c
LEX_SOURCES = $(LEX_DIR)/plan.c $(LEX_DIR)/run.c $(LEX_DIR)/parallel.c $(LEX_DIR)/bank.c \
	$(LEX_DIR)/choices.c $(LEX_MACHINE) $(WORD_MACHINE)/tisa_ref.c
LEX_OBJ = $(patsubst %.c,$(WORD_DIR)/%.o,$(LEX_SOURCES)) $(WORD_DIR)/scan.o $(WORD_DIR)/choices.o
LEX_ADAPTER = $(WORD_DIR)/$(LEX_DIR)/cesta.o
LEX_LIBRARY = $(WORD_DIR)/libgslt_lexical.a

$(WORD_DIR):
	@mkdir -p $@

$(WORD_KERNEL): langdef/tcalc/RegionWords.module tools/compile_grammar.metta lib/checker_session.metta $(WORD_HOST) | $(WORD_DIR)
	$(WORD_RUN) tools/compile_grammar.metta $@.new tcalc/RegionWords.module Program Kernel
	sh tools/generated_artifact.sh publish $@.new $@

$(WORD_DIR)/scan.tcalc: $(LEX_DIR)/scan.words
$(WORD_DIR)/choices.tcalc: $(LEX_DIR)/choices.words
$(WORD_DIR)/double.tcalc: tests/tcalc/words/double.words
$(addprefix $(WORD_DIR)/,scan.tcalc choices.tcalc double.tcalc): tools/compile_words.metta \
		native/tcalc/words/source.metta $(WORD_KERNEL) $(WORD_HOST)
	$(WORD_RUN) tools/compile_words.metta $(WORD_KERNEL) $(filter %.words,$^) $@.new
	sh tools/generated_artifact.sh publish $@.new $@

$(WORD_LOWER): native/tcalc/words/emit.c native/tcalc/words/lower.c native/tcalc/words/lower.h \
		$(TISA_REFERENCE_TEST_DEPS) $(call tcalc_small,plain) mk/compiled_cesta.mk | $(WORD_DIR)
	$(WORD_CC) $(WORD_CFLAGS) -pthread -D_POSIX_C_SOURCE=200809L \
		$(filter native/tcalc/words/%.c %.o,$^) $(WORD_MACHINE)/tisa_ref.c \
		$(WORD_MACHINE)/tisa_x86.c $(WORD_MACHINE)/tisa_code.c $(WORD_MACHINE)/tisa_print.c -Wl,--gc-sections -o $@

$(WORD_DIR)/%.h $(WORD_DIR)/%.S $(WORD_DIR)/%.tisa &: $(WORD_DIR)/%.tcalc $(WORD_LOWER)
	@set -e; dir=$$(mktemp -d $(WORD_DIR)/emit.XXXXXXXX); trap 'rm -rf "$$dir"' EXIT; \
	$(WORD_LOWER) $< ce_$* "$$dir/$*.S" "$$dir/$*.h" >"$$dir/$*.tisa"; \
	for ext in S h tisa; do sh tools/generated_artifact.sh publish "$$dir/$*.$$ext" "$(WORD_DIR)/$*.$$ext"; done

$(WORD_DIR)/$(LEX_DIR)/run.o: $(WORD_DIR)/scan.h
$(WORD_DIR)/$(LEX_DIR)/choices.o: $(WORD_DIR)/choices.h
$(WORD_DIR)/$(LEX_DIR)/bank.o: $(WORD_DIR)/lexicons.h
$(LEX_ADAPTER): private WORD_CFLAGS += -DCE_EXTERNAL_LEXER
$(WORD_DIR)/%.o: %.c mk/compiled_cesta.mk
	@mkdir -p $(@D)
	$(WORD_CC) $(WORD_CFLAGS) -MMD -MP -c $< -o $@
$(WORD_DIR)/scan.o $(WORD_DIR)/choices.o: $(WORD_DIR)/%.o: $(WORD_DIR)/%.S
	$(WORD_CC) -c $< -o $@
-include $(LEX_OBJ:.o=.d) $(LEX_ADAPTER:.o=.d)

.PHONY: cesta-compiled gslt-lexical test-tisa-funded check-tisa-tables
$(LEX_LIBRARY): $(LEX_OBJ) | check-tisa-tables
	$(AR) rcs $@.new $^ && mv $@.new $@
gslt-lexical: $(LEX_LIBRARY)
cesta-compiled: $(LEX_ADAPTER) $(LEX_LIBRARY)
	+$(MAKE) -C "$(CESTA_SOURCE)" CC="$(WORD_CC)" CESTA_OUT=build/compiled \
		CPPFLAGS="-DCE_EXTERNAL_LEXER -pthread -Wl,--gc-sections" CESTA_LEXER="$(abspath $(LEX_ADAPTER) $(LEX_LIBRARY))" build/compiled/cesta

check-tisa-tables: $(CESTA_SOURCE)/build/cesta | $(WORD_DIR)
	$(CESTA_SOURCE)/build/cesta tables header $(WORD_MACHINE)/Instructions.data -o $(WORD_DIR)/tisa_rows.h
	cmp $(WORD_DIR)/tisa_rows.h $(WORD_MACHINE)/tisa_rows.h

test-tisa-funded: runtime/test_tisa_funded-$(BUILD_OBJ_TAG) $(WORD_HOST) check-tisa-tables
	$<
	$(WORD_RUN) tests/tisa/funded.metta "$(abspath $(CESTA_SOURCE))/build/cesta"

$(CESTA_SOURCE)/build/cesta: FORCE
	+$(MAKE) -C "$(CESTA_SOURCE)" CC="$(WORD_CC)" build/cesta

# These are inputs from the independent bootstrap. The next generation
# must still derive each of its grammar files from the original modules.
WORD_FREEZE_INPUTS = $(addprefix $(CESTA_SOURCE)/src/,base.c grammar.c dfa.c) \
	$(LEX_DIR)/plan.c $(LEX_MACHINE)
$(WORD_DIR)/freeze-lexicons: $(LEX_DIR)/freeze.c $(LEX_DIR)/lexical.h \
		$(patsubst %.c,$(WORD_DIR)/check/%.o,$(WORD_FREEZE_INPUTS))
	$(WORD_CC) $(WORD_CFLAGS) $(filter %.c %.o,$^) -Wl,--gc-sections -o $@

$(WORD_DIR)/lexicons.h: $(WORD_DIR)/freeze-lexicons $(wildcard $(CESTA_SOURCE)/grammar/*) \
		$(CESTA_SOURCE)/src/module.c $(CESTA_SOURCE)/Makefile mk/compiled_cesta.mk | $(CESTA_SOURCE)/build/cesta
	$< $(CESTA_SOURCE)/grammar/TheoryModule.cf - $(CESTA_SOURCE)/build/C11.cf - \
		$(CESTA_SOURCE)/build/CPPGNU.cf - $(foreach profile,CGNU CGNUC11 CClang CClangC11,\
		$(CESTA_SOURCE)/build/CGNU.cf $(CESTA_SOURCE)/grammar/$(profile).profile) >$@.new
	sh tools/generated_artifact.sh publish $@.new $@

# These are two clients of the same four implementations. Retain the
# literal Transform and machine sources alongside the linked image.
WORD_CHECK_SOURCES = $(addprefix $(CESTA_SOURCE)/src/,base.c grammar.c dfa.c forest.c) \
	$(LEX_DIR)/plan.c $(LEX_DIR)/run.c $(LEX_DIR)/parallel.c $(LEX_DIR)/choices.c $(LEX_MACHINE) \
	$(WORD_MACHINE)/tisa_ref.c $(WORD_MACHINE)/tisa_print.c $(WORD_MACHINE)/text/tisa_load.c
WORD_CHECK_OBJECTS = $(patsubst %.c,$(WORD_DIR)/check/%.o,$(WORD_CHECK_SOURCES))
$(WORD_DIR)/check/$(LEX_DIR)/run.o: $(WORD_DIR)/scan.h
$(WORD_DIR)/check/$(LEX_DIR)/choices.o: $(WORD_DIR)/choices.h
$(WORD_CHECK_OBJECTS): $(WORD_DIR)/check/%.o: %.c mk/compiled_cesta.mk
	@mkdir -p $(@D)
	$(WORD_CC) $(WORD_CFLAGS) -DTISA_DEV_REFERENCE=1 -MMD -MP -c $< -o $@
-include $(WORD_CHECK_OBJECTS:.o=.d)

$(WORD_DIR)/test-lexical: tests/tcalc/words/lexical.c $(WORD_DIR)/double.S $(WORD_DIR)/double.h
$(WORD_DIR)/observe: tests/tcalc/words/observe.c
$(WORD_DIR)/observe: private WORD_CHECK_FLAGS = -Wl,--wrap=calloc,--wrap=realloc,--wrap=malloc
$(WORD_DIR)/test-lexical $(WORD_DIR)/observe: $(WORD_CHECK_OBJECTS) $(WORD_DIR)/$(LEX_DIR)/bank.o \
		$(WORD_DIR)/scan.S $(WORD_DIR)/choices.S
	$(WORD_CC) $(WORD_CFLAGS) -pthread -DTISA_DEV_REFERENCE=1 $(filter %.c %.S %.o,$^) \
		$(WORD_CHECK_FLAGS) -Wl,--gc-sections -o $@

$(WORD_DIR)/Kernel.reader: langdef/tcalc/RegionWords.module lib/gslt/compilation/texts.metta \
		tools/compile_grammar.metta lib/checker_session.metta $(WORD_HOST) | $(WORD_DIR)
	$(WORD_RUN) tools/compile_grammar.metta --reader transform $@.new tcalc/RegionWords.module Program Kernel
	sh tools/generated_artifact.sh publish $@.new $@

$(WORD_DIR)/Example.reader: tests/tcalc/words/Example.module lib/gslt/compilation/texts.metta \
		tools/compile_grammar.metta lib/checker_session.metta $(WORD_HOST) | $(WORD_DIR)
	$(WORD_RUN) tools/compile_grammar.metta --reader transform $@.new $(abspath $<) Syntax Phrase
	sh tools/generated_artifact.sh publish $@.new $@

.PHONY: test-cesta-lexical test-cesta-compiled test-cesta-self-parse bench-cesta-compiled
test-cesta-lexical: $(WORD_DIR)/test-lexical $(WORD_DIR)/scan.tisa $(WORD_DIR)/choices.tisa $(WORD_DIR)/observe $(WORD_DIR)/Example.reader
	$< $(WORD_DIR)/scan.tisa $(CESTA_SOURCE)/grammar/TheoryModule.cf $(CESTA_SOURCE)/grammar/*.module
test-cesta-compiled: cesta-compiled test-cesta-lexical test-tisa-funded $(WORD_DIR)/Kernel.reader
	$(WORD_RUN) cesta/tests/compiled_lexer.metta $(abspath $(CESTA_SOURCE))/build/compiled/cesta $(abspath $(WORD_HOST))

test-cesta-self-parse: cesta-compiled
	$(WORD_RUN) cesta/tests/compiled_lexer.metta $(abspath $(CESTA_SOURCE))/build/compiled/cesta sources

bench-cesta-compiled: test-cesta-compiled
	$(WORD_RUN) benchmarks/cesta/lexical.metta

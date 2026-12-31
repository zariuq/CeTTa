# The grammar and the syntax tree are shared by independent native tools
# and by the module compiler in the host.
GSLT_COMPILER_INPUTS := lib/lib_ast.metta langdef/parsers/module_v1.cf \
	$(wildcard lib/tcalc_gslt*.metta lib/gslt/*/*.metta lib/gslt/*/*/*.metta)
GSLT_MODULE_DIR = runtime/gslt-build/$(BUILD_OBJ_TAG)
GSLT_CESTA = $(addprefix $(CESTA_SOURCE)/src/,base.c digest.c atom.c grammar.c dfa.c forest.c lr.c scope.c tree.c)
GSLT_MODULE_SOURCES = native/gslt/parse.c native/gslt/module.c native/gslt/gslt.c native/gslt/token.c \
		experiments/gslt2parse_foundation/native/regular_span_dfa_v1.c $(GSLT_CESTA)
GSLT_MODULE_OBJ = $(patsubst %.c,$(GSLT_MODULE_DIR)/%.o,$(GSLT_MODULE_SOURCES))
GSLT_MODULE_LIB = $(GSLT_MODULE_DIR)/libgslt.a
GSLT_MODULE_INCLUDES = -I$(CESTA_SOURCE)/src -I$(GSLT_MODULE_DIR) -Isrc

SRC += native/gslt/cetta_parser.c
native/gslt/cetta_parser.%.o: private CFLAGS += -I$(CESTA_SOURCE)/src

GSLT_IDENTIFIERS = lib/gslt/syntax/identifiers.metta
$(GSLT_MODULE_DIR)/module_grammar.h: langdef/parsers/module_v1.cf native/gslt/embed.py \
		$(GSLT_IDENTIFIERS) langdef/bnf/bnfc_lexical_policy_v1.metta tools/gslt2parse_schema_v1.py
	@mkdir -p $(@D)
	python3 -B native/gslt/embed.py module_source=$< identifiers=$(GSLT_IDENTIFIERS) >$@
GSLT_JUDGMENTS = lib/gslt/compilation/judgments.metta
GSLT_PROFILES = lib/gslt/presentation/profile_data.metta
$(GSLT_MODULE_DIR)/structural.h: native/gslt/Structural.module native/gslt/embed.py \
		$(GSLT_JUDGMENTS) $(GSLT_PROFILES) tools/gslt2parse_schema_v1.py
	@mkdir -p $(@D)
	python3 -B native/gslt/embed.py structural_module=$< premises=$(GSLT_JUDGMENTS) \
		profile_signatures=$(GSLT_PROFILES) >$@.new && mv $@.new $@

$(GSLT_MODULE_DIR)/native/gslt/parse.o: $(GSLT_MODULE_DIR)/module_grammar.h
$(GSLT_MODULE_DIR)/native/gslt/module.o: $(GSLT_MODULE_DIR)/structural.h
$(GSLT_MODULE_DIR)/native/gslt/token.o: $(GSLT_MODULE_DIR)/token_rules.h
$(GSLT_MODULE_DIR)/token_rules.h: langdef/bnf/lbnf_source_v1.metta native/gslt/embed.py \
		langdef/bnf/bnfc_lexical_policy_v1.metta langdef/bnf/regular_token_value_compiler_v1.metta \
		$(GSLT_IDENTIFIERS) tools/gslt2parse_schema_v1.py
	@mkdir -p $(@D)
	python3 -B native/gslt/embed.py token_rules=$< >$@.new && mv $@.new $@
$(filter $(GSLT_MODULE_DIR)/$(CESTA_SOURCE)/%,$(GSLT_MODULE_OBJ)): private CFLAGS := $(subst -O3,-O2,$(CFLAGS))
$(GSLT_MODULE_OBJ): $(GSLT_MODULE_DIR)/%.o: %.c native/gslt/build.mk | $(if $(filter 1,$(CESTA_BUILD)),$(CESTA))
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(GSLT_MODULE_INCLUDES) -ffunction-sections -fdata-sections -MMD -MP -c $< -o $@
-include $(GSLT_MODULE_OBJ:.o=.d)

.PHONY: gslt
gslt: $(GSLT_MODULE_LIB)
$(GSLT_MODULE_LIB): $(GSLT_MODULE_OBJ)
	$(AR) rcs $@.new $^ && mv $@.new $@

$(GSLT_MODULE_DIR)/parse-test: tests/gslt/parse.c $(GSLT_MODULE_LIB)
	$(CC) $(CFLAGS) $(GSLT_MODULE_INCLUDES) -Inative/gslt $^ -Wl,--gc-sections -o $@

$(GSLT_MODULE_DIR)/client: tests/gslt/client.c $(GSLT_MODULE_LIB)
	$(CC) $(CFLAGS) -Inative/gslt $^ -Wl,--gc-sections -o $@

.PHONY: test-gslt-reader test-gslt-syntax test-gslt-client test-gslt-observations
test-all: test-gslt-reader test-gslt-observations
test-gslt-client: $(GSLT_MODULE_DIR)/client
	$<

test-gslt-syntax: $(GSLT_MODULE_DIR)/parse-test test-gslt-client
	$<

test-gslt-reader: test-gslt-syntax $(BIN) tests/gslt/module_reader.metta
	@set -e -o pipefail; for dialect in he petta; do \
		$(BIN) --quiet --lang $$dialect tests/gslt/module_reader.metta | grep -Fx -e '(module-reader passed)' -e '[(module-reader passed)]'; \
	done

test-gslt-observations: $(BIN) tests/gslt/observations.metta tests/gslt/declarations.metta tests/gslt/Dispatch.module \
		tests/gslt/Claims.module tests/gslt/BatchScopes.module examples/oslf/Rounds.module examples/oslf/Deliveries.module \
		tests/oslf/ScopedOutput.module tests/oslf/Collections.module tests/gslt/Availability.module \
		tests/tcalc/name_sorts.module tests/tcalc/judgment_collections.module tests/tcalc/deep_keep.module \
		tests/tcalc/modules/gslt/AllOk.module tests/tcalc/modules/names/EndSorts.module \
		tests/tcalc/modules/names/FieldNames.module tests/tcalc/modules/names/TestedValues.module tests/tcalc/modules/names/SiblingTests.module \
		tests/tcalc/modules/names/TestsOnValues.module tests/tcalc/modules/names/SlotsMore.module \
		tests/tcalc/local_premises.module tests/tcalc/member_values.module tests/gslt/Guards.module examples/PeerReview.module \
		tests/tcalc/modules/oslf/PiParallel.module \
		tests/tcalc/modules/gslt/Rho.module tests/tcalc/modules/gslt/ExchangeBesideRest.module \
		tests/tcalc/modules/names/AbsentBelow.module tests/tcalc/guarded_equations.module langdef/dedukti/DeduktiLogic.module \
		tests/tcalc/modules/names/BareSides.module tests/tcalc/modules/names/LoneCross.module \
		tests/tcalc/calculator/fixtures/multi_anon_binder_order.module tests/tcalc/modules/names/Slots.module \
		tests/gslt/Formation.module tests/gslt/Outcomes.module tests/gslt/Paths.module tests/tcalc/result_parameters.module \
		tests/tcalc/hidden_moves.module tests/langdef/notation/plain_names.module tests/langdef/notation/orders.module \
		tests/tcalc/modules/gslt/LexicalRules.module tests/tcalc/modules/gslt/Exporting.module langdef/relay/Dependent.module
	@set -e -o pipefail; for dialect in he petta; do \
		$(BIN) --quiet --lang $$dialect tests/gslt/observations.metta | grep -Fx -e '(gslt-observations passed)' -e '[(gslt-observations passed)]'; \
	done

# Compare concise clauses to their expanded declarations and check the
# reason attached to each refused spelling.
.PHONY: test-gslt-short
test-gslt-short: $(BIN) tests/tcalc/short_forms.metta tests/tcalc/short_forms.expected \
		tests/tcalc/short_forms.module tests/tcalc/short_forms_in_words.module
	@set -e -o pipefail; for dialect in he petta; do \
		$(BIN) --no-results --lang $$dialect tests/tcalc/short_forms.metta | diff -u tests/tcalc/short_forms.expected -; \
	done

# Independent comparison on ordinary theories across the checkout.
.PHONY: test-gslt-agreement gslt-projections
$(GSLT_MODULE_DIR)/projections: tests/gslt/projections.c $(GSLT_MODULE_LIB)
	$(CC) $(CFLAGS) $(GSLT_MODULE_INCLUDES) -Inative/gslt $^ -Wl,--gc-sections -o $@

gslt-projections: $(GSLT_MODULE_DIR)/projections
	$<

GSLT_MODULE_PAGES = tests/tcalc tests/langdef/notation tests/gslt tests/oslf examples langdef lib
GSLT_AGREEMENT = \
	find $(GSLT_MODULE_PAGES) -name '*.module' -type f -print0 \
	  | LC_ALL=C sort -z | xargs -0 -r -n 12 $(BIN) --no-results --lang petta tests/gslt/agreement.metta

test-gslt-agreement: $(BIN) tests/gslt/agreement.metta tests/gslt/declarations.metta test-gslt-short
	@set -e -o pipefail; $(GSLT_AGREEMENT) \
	  | awk '/^shared / { shared++; next } /^general / { general++; next } /^declined / { declined++; next } { print; bad=1 } \
	    END { print shared+0, "shared,", general+0, "authored only,", declined+0, "without a program"; \
	          if (!shared || bad) exit 1 }'

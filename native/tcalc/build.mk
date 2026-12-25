# The transform calculus lane: `cetta --lang tcalc`.
#
# The core is the Cesta unit tcalc_core.cesta: ownership contracts over the
# plain C of tcalc_core.c.  What compiles is its export, tcalc_core.export.c,
# which is checked in, so building with CESTA_BUILD=0 needs no Cesta tool.
# With CESTA_BUILD=1 the export is made again whenever the core changes, which
# runs Cesta's ownership check: a core the check refuses does not build.
TCALC_CORE = native/tcalc/tcalc_core.export.c
# The call records, the machine code and the guest issuers are pinned together.
# No source discovery in adjacent checkouts. See native/tcalc/SOURCES.
override TCALC_REF_DIR := native/tcalc/reference
# Shared libraries cannot reuse the executable's local-exec TLS objects.
TCALC_PIC_CFLAGS := $(if $(filter 1,$(ENABLE_PIC)),-fPIC)
TCALC_REF_BUILD_DIR := runtime/tcalc/pinned-reference$(if $(TCALC_PIC_CFLAGS),.pic)
TCALC_VENDOR_LOCK := native/tcalc/vendor.sha256

.PHONY: check-tcalc-vendor
check-tcalc-vendor: $(TCALC_VENDOR_LOCK)
	@sha256sum --quiet -c $<

TCALC_SOLVER = $(addprefix $(TCALC_REF_BUILD_DIR)/,tcalc_solver.o tcalc_premises.o)
ifeq ($(shell uname -m),x86_64)
TCALC_SOLVER_IMAGES = $(addprefix $(TCALC_REF_BUILD_DIR)/tcalc_x86_,core.o ext.o ho_v2.o queries.o eq.o)
TCALC_SOLVER += $(TCALC_SOLVER_IMAGES)
endif
# Check the complete pin once per build, including incremental builds.
$(TCALC_SOLVER): $(TCALC_VENDOR_LOCK) native/tcalc/build.mk | check-tcalc-vendor
$(TCALC_REF_BUILD_DIR):
	@mkdir -p $@

# The solver reads and makes its terms in the table of the core.
$(TCALC_REF_BUILD_DIR)/tcalc_solver.o: $(TCALC_REF_BUILD_DIR)/%.o: native/tcalc/%.c | $(TCALC_REF_BUILD_DIR)
	$(CC) $(TCALC_PIC_CFLAGS) -std=c11 -O2 -Wall -Wextra $(WERROR_FLAG) -MMD -MP -c $< -o $@

$(TCALC_REF_BUILD_DIR)/tcalc_premises.o: $(TCALC_REF_BUILD_DIR)/%.o: $(TCALC_REF_DIR)/%.c | $(TCALC_REF_BUILD_DIR)
	$(CC) $(TCALC_PIC_CFLAGS) -std=c11 -O2 -Wall -Wextra $(WERROR_FLAG) -MMD -MP -c $< -o $@
-include $(addprefix $(TCALC_REF_BUILD_DIR)/,tcalc_solver.d tcalc_premises.d)

$(TCALC_REF_BUILD_DIR)/tcalc_x86_ho_v2.o: $(TCALC_REF_DIR)/x86/tcalc_x86_ho.S

# Equal assembly mnemonics can have different encodings. Preprocess the
# included body with the selected compiler, then use the same assembler
# as the external proof inputs and the flat kernel.
$(TCALC_REF_BUILD_DIR)/tcalc_x86_%.o: $(TCALC_REF_DIR)/x86/tcalc_x86_%.S native/tcalc/build.mk | $(TCALC_REF_BUILD_DIR)
	@set -eu; text=$$(mktemp "$@.XXXXXX"); trap 'rm -f "$$text"' EXIT; \
	$(CC) -E -P -x assembler-with-cpp "$<" -o "$$text"; \
	as --64 "$$text" -o "$@"

# The scoped frontier is built here. The independent tcalc_calls.c
# snapshot is available to development comparisons only.
TCALC_INFERENCE := runtime/tcalc/inference.$(BUILD_OBJ_TAG).o
$(TCALC_INFERENCE): native/tcalc/tcalc_inference.c native/tcalc/tcalc_frontier.h \
		native/tcalc/tcalc_replay.inc native/tcalc/tcalc_admission.inc native/tcalc/tcalc_subqueries.inc \
		native/tcalc/build.mk $(TCALC_VENDOR_LOCK) | check-tcalc-vendor
	@mkdir -p $(@D)
	$(CC) $(TCALC_PIC_CFLAGS) -std=c11 -O2 -Wall -Wextra $(WERROR_FLAG) -I$(TCALC_REF_DIR) -MMD -MP -c $< -o $@
-include $(TCALC_INFERENCE:.o=.d)
TCALC_LINK = $(TCALC_INFERENCE) $(TCALC_SOLVER)
# What a program needs beside the solver's objects to link it without the rest of the calculus.
TCALC_TABLE = $(TCALC_CORE) native/tcalc/tcalc_binder.c native/tcalc/tcalc_derivation.c native/tcalc/tcalc_formation.c
TCALC_TABLE_CFLAGS = -D_POSIX_C_SOURCE=200809L -Inative/tcalc -ffunction-sections -fdata-sections -Wl,--gc-sections

TCALC_CORE_SRC = $(TCALC_CORE) $(addprefix native/tcalc/,tcalc_binder.c tcalc_scoped.c tcalc_collection.c tcalc_formation.c tcalc_enumeration.c tcalc_context.c tcalc_derivation.c tcalc_proofs.c tcalc_prove.c tcalc_functional.c)
TCALC_SRC = $(TCALC_CORE_SRC) $(addprefix native/tcalc/,tcalc_syntax.c tcalc_notation.c tcalc_cli.c tcalc_x86.c tcalc_compiled.c tcalc_pool.c tcalc_binary.c)
TCALC_REF_CLIENTS := $(addprefix native/tcalc/,tcalc_scoped tcalc_syntax tcalc_proofs)
$(foreach tag,.o .stage0.o .runtime-stats.o,$(addsuffix .$(BUILD_OBJ_TAG)$(tag),$(TCALC_REF_CLIENTS))): $(TCALC_VENDOR_LOCK)
native/tcalc/tcalc_scoped.%.o: CFLAGS += -I$(TCALC_REF_DIR)
native/tcalc/tcalc_syntax.%.o native/tcalc/tcalc_proofs.%.o: CFLAGS += -I$(TCALC_REF_DIR)
native/tcalc/tcalc_syntax.%.o: native/tcalc/tcalc_judgments.inc native/tcalc/tcalc_judgment_names.inc native/tcalc/tcalc_frontier.h
native/tcalc/tcalc_syntax.%.o: $(TCALC_REF_DIR)/tcalc_binder_name.h
TCALC_OWNERSHIP = cd native/tcalc && $(CESTA) export-c --std=c11 tcalc_core.cesta
TCALC_OWNERSHIP_FLAGS = -- -I. -D_POSIX_C_SOURCE=200809L
# The MeTTa module, its proof guest sessions, and native CeTTa spaces link into the host.
SRC += $(TCALC_SRC) native/tcalc/tcalc_cetta_module.c native/tcalc/guest_session.c native/megalodon/mg_live_guest.c native/tcalc/guest_manifest.c native/tcalc/tcalc_space.c

# Pinned starting theories use the JSON value reader in every build.
ifeq ($(ENABLE_JSON_GSLT),0)
SRC += native/json_direct_v1.c
endif

TCALC_HEADERS = $(addprefix native/tcalc/,tcalc_functional.h tcalc_core.h tcalc_flat_layout.h tcalc_records.h tcalc_term_facts.h tcalc_syntax.h tcalc_notation.h \
	tcalc_cli.h tcalc_x86.h tcalc_proofs.h tcalc_compiled.h tcalc_binder.h tcalc_spelling.inc tcalc_term_memo.h tcalc_scoped.h tcalc_collection.h tcalc_formation.h tcalc_context.h tcalc_derivation.h tcalc_frontier.h tcalc_judgments.inc tcalc_judgment_names.inc tcalc_relation_calls.inc tcalc_presentations.inc tcalc_pool.h tcalc_cursor.h tcalc_binary.h x86/ordinary_flat_cesta.h \
	tcalc_lists.generated.h tcalc_axes_enums.generated.h tcalc_axes_names.generated.h \
	tcalc_fire.generated.h) \
	src/runner.h src/generated/runner_axes.generated.h src/generated/runner_lists.generated.h \
	native/kernel/kernel.h native/kernel/tcalc_bridge.h native/kernel/batch.h
# The unit's sources: the calculus, the storage (persistent maps of atoms and
# the stores built on them) and the run by delta it includes, and the adapter
# of backend x86-flat.
TCALC_UNIT = native/tcalc/tcalc_core.c native/tcalc/tcalc_store.c native/tcalc/tcalc_trie.c native/tcalc/tcalc_plan.c \
	native/tcalc/tcalc_delta.c \
	native/tcalc/tcalc_flat.c native/tcalc/tcalc_kernel.c

ifeq ($(CESTA_BUILD),1)
# The export is a tracked generated artifact (tools/generated_artifact.sh): its identity names the core,
# the unit and its headers and the Cesta tool's own sources, so a fresh checkout uses the export as it is
# and a change of any of them exports (and checks) the core again.
TCALC_CORE_INPUTS = native/tcalc/tcalc_core.cesta $(TCALC_UNIT) $(TCALC_HEADERS) \
	$(sort $(wildcard $(CESTA_SOURCE)/src/*.[ch] $(CESTA_SOURCE)/grammar/* $(CESTA_SOURCE)/presentations/*)) \
	$(CESTA_SOURCE)/Makefile $(CESTA_SOURCE)/tools/embed.c
$(TCALC_CORE): $(TCALC_CORE_INPUTS) | $(CESTA)
	@set -eu; \
	if sh tools/generated_artifact.sh current $@.identity $@ -- $(TCALC_CORE_INPUTS); then exit 0; fi; \
	($(TCALC_OWNERSHIP) -o tcalc_core.export.c.new $(TCALC_OWNERSHIP_FLAGS)); \
	sh tools/generated_artifact.sh publish $@.new $@; \
	sh tools/generated_artifact.sh record $@.identity -- $(TCALC_CORE_INPUTS)
endif

# backend x86-flat: the flat_fire runtime image, copied from the compiled tcalc
# artifacts (native/tcalc/x86/SOURCES), assembled as is and linked on x86-64.
# Without it the decider is absent and backend x86-flat says so.
TCALC_X86_DIR = native/tcalc/x86
TCALC_X86_OBJ = $(TCALC_X86_DIR)/ordinary_flat_cesta_runtime.o
TCALC_COMPILED ?=
ifeq ($(shell uname -m),x86_64)
TCALC_X86_LINK = $(TCALC_X86_OBJ)
OBJ += $(TCALC_X86_OBJ)
endif

$(TCALC_X86_OBJ): $(TCALC_X86_DIR)/ordinary_flat_cesta_runtime.S $(TCALC_X86_DIR)/ordinary_flat_cesta_linked.text
	as --64 -I $(TCALC_X86_DIR) -o $@ $<
TCALC_TEST_DIR ?= runtime/tcalc

# Direct source compilation and witness replay with the adjoining GSLT
# library. The strict target also fails for named presentation gaps.
TCALC_GSLT_SOURCE ?= $(abspath $(METTAPEDIA_LEAN_CHECKOUT)/../../metta/gslt)
TCALC_CORPUS_DIR ?= $(TCALC_TEST_DIR)/gslt-corpus
TCALC_CORPUS_JOBS ?= 1
.PHONY: test-tcalc-gslt test-tcalc-gslt-strict
test-tcalc-gslt-strict: private TCALC_COMPLETENESS = --require-complete
test-tcalc-gslt test-tcalc-gslt-strict: $(BIN) $(TCALC_TEST_DIR)/tcalc_set_history
	python3 -B tests/tcalc/check_micromath_history.py "$(abspath $(BIN))" "$(TCALC_GSLT_SOURCE)/module/MicromathKernel.module" \
		"$(TCALC_CORPUS_DIR)/set-history" --client "$(TCALC_TEST_DIR)/tcalc_set_history"
	python3 -B tests/tcalc/check_transform_corpus.py "$(abspath $(BIN))" "$(TCALC_GSLT_SOURCE)" "$(TCALC_CORPUS_DIR)" \
		--library "$(METTAPEDIA_LEAN_CHECKOUT)/artifacts/upstream-authoring-20261008" \
		--library "$(METTAPEDIA_LEAN_CHECKOUT)/artifacts/oslf-languages" \
		--jobs "$(TCALC_CORPUS_JOBS)" --history-client "$(TCALC_TEST_DIR)/tcalc_set_history" --authored $(TCALC_COMPLETENESS) \
		$(if $(filter 1,$(ENABLE_PRIME_CAUSAL_RECEIPTS)),,--without-history)
TCALC_TEST_CFLAGS ?= -O2 -g -std=c11 -Wall -Wextra -Wpedantic -Werror -Wshadow \
	-Wconversion -Wno-sign-conversion -D_POSIX_C_SOURCE=200809L
TCALC_SANITIZE_CFLAGS ?= -O1 -g -std=c11 -Wall -Wextra -Werror -D_POSIX_C_SOURCE=200809L \
	-fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer
TCALC_TEST_INCLUDES = -Inative/tcalc -I$(TCALC_REF_DIR)
TCALC_FIXTURES = $(sort $(wildcard tests/tcalc/*.tcalc tests/tcalc/*.rho tests/tcalc/*.chr))

$(TCALC_TEST_DIR):
	mkdir -p $@

# The core, the reader and the runner on their own, without the rest of CeTTa.
# The command line reads the entry tcalc.shortcuts of checked execution (src/checked.h).
$(TCALC_TEST_DIR)/tcalc_main: tests/tcalc/tcalc_main.c $(TCALC_SRC) $(TCALC_UNIT) $(TCALC_HEADERS) $(CHECKED_DEPS) $(TCALC_X86_LINK) $(TCALC_LINK) | $(TCALC_TEST_DIR)
	$(CC) $(TCALC_TEST_CFLAGS) $(TCALC_TEST_INCLUDES) $< $(TCALC_SRC) $(CHECKED_SRC) $(TCALC_X86_LINK) $(TCALC_LINK) -o $@

$(TCALC_TEST_DIR)/tcalc_main_sanitized: tests/tcalc/tcalc_main.c $(TCALC_SRC) $(TCALC_UNIT) $(TCALC_HEADERS) $(CHECKED_DEPS) $(TCALC_X86_LINK) $(TCALC_LINK) | $(TCALC_TEST_DIR)
	$(CC) $(TCALC_SANITIZE_CFLAGS) $(TCALC_TEST_INCLUDES) $< $(TCALC_SRC) $(CHECKED_SRC) $(TCALC_X86_LINK) $(TCALC_LINK) -o $@

# Each fixture's output, read by the standalone core (with sanitizers) and by
# the cetta binary, must equal its .expected file: with the core's shortcuts
# taken, and with them checked (CETTA_CHECK=tcalc.shortcuts=checked: every
# successor also computed in full and compared, a disagreement reported in the
# output).  The harness is the one the rho lane's fixtures run under,
# tests/run_fixtures.sh.
define tcalc_check
	@sh tests/run_fixtures.sh "tcalc, $(2)" "$(1)" \
		CETTA_CHECK=tcalc.shortcuts=fast CETTA_CHECK=tcalc.shortcuts=checked -- $(TCALC_FIXTURES)
endef

.PHONY: test-tcalc-core test-tcalc
SUITE_CORRECTNESS_GATES += test-tcalc-core test-tcalc
$(TCALC_TEST_DIR)/tcalc_successors_test: tests/tcalc/tcalc_successors_test.c $(TCALC_SRC) $(TCALC_UNIT) $(TCALC_HEADERS) $(TCALC_LINK) | $(TCALC_TEST_DIR)
	$(CC) $(TCALC_SANITIZE_CFLAGS) $(TCALC_TEST_INCLUDES) $< $(TCALC_CORE_SRC) native/tcalc/tcalc_syntax.c $(TCALC_LINK) -o $@

$(TCALC_TEST_DIR)/tcalc_decide_test: tests/tcalc/tcalc_decide_test.c $(TCALC_SRC) $(TCALC_UNIT) $(TCALC_HEADERS) $(TCALC_LINK) | $(TCALC_TEST_DIR)
	$(CC) $(TCALC_SANITIZE_CFLAGS) $(TCALC_TEST_INCLUDES) $< $(TCALC_CORE_SRC) native/tcalc/tcalc_syntax.c $(TCALC_LINK) -o $@

$(TCALC_TEST_DIR)/tcalc_context_test $(TCALC_TEST_DIR)/tcalc_set_history $(TCALC_TEST_DIR)/tcalc_random_questions: $(TCALC_TEST_DIR)/%: tests/tcalc/%.c $(TCALC_CORE_SRC) native/tcalc/tcalc_syntax.c native/tcalc/tcalc_pool.c $(TCALC_UNIT) $(TCALC_HEADERS) $(TCALC_LINK) | $(TCALC_TEST_DIR)
	$(CC) $(TCALC_TEST_CFLAGS) $(TCALC_TEST_INCLUDES) $< $(TCALC_CORE_SRC) native/tcalc/tcalc_syntax.c native/tcalc/tcalc_pool.c $(TCALC_LINK) -o $@

$(TCALC_TEST_DIR)/tcalc_compiled_test: tests/tcalc/tcalc_compiled_test.c $(TCALC_SRC) $(TCALC_UNIT) $(TCALC_HEADERS) $(TCALC_LINK) | $(TCALC_TEST_DIR)
	$(CC) $(TCALC_SANITIZE_CFLAGS) $(TCALC_TEST_INCLUDES) $< $(TCALC_CORE_SRC) \
		native/tcalc/tcalc_compiled.c native/tcalc/tcalc_pool.c native/tcalc/tcalc_binary.c $(TCALC_LINK) -o $@

$(TCALC_TEST_DIR)/tcalc_allocation_faults: tests/tcalc/tcalc_allocation_faults.c $(TCALC_SRC) $(TCALC_UNIT) $(TCALC_HEADERS) $(TCALC_LINK) | $(TCALC_TEST_DIR)
	$(CC) $(TCALC_SANITIZE_CFLAGS) $(TCALC_TEST_INCLUDES) $< $(TCALC_CORE_SRC) native/tcalc/tcalc_syntax.c \
		$(TCALC_LINK) -Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc -o $@

# The rules' join plans (tcalc_plan.c), as tcalc_main --plans writes them, for
# the programs of tests/tcalc/plans: each equal to its .plans file.
define tcalc_plans_check
	@set -eu; failures=0; count=0; \
	for f in tests/tcalc/plans/*.tcalc; do \
		count=$$((count + 1)); \
		out=$$($(1) --plans "$$f" 2>&1) || true; \
		if [ "$$out" != "$$(cat "$${f%.tcalc}.plans")" ]; then echo "FAIL: $$f (plans)"; \
			printf '%s\n' "$$out" | diff "$${f%.tcalc}.plans" - | head -20; failures=$$((failures + 1)); fi; \
	done; \
	[ $$failures -eq 0 ]; \
	echo "PASS: the join plans of $$count programs (tests/tcalc/plans)"
endef

test-tcalc-core: $(TCALC_TEST_DIR)/tcalc_main_sanitized $(TCALC_TEST_DIR)/tcalc_successors_test $(TCALC_TEST_DIR)/tcalc_decide_test $(TCALC_TEST_DIR)/tcalc_allocation_faults \
		$(TCALC_TEST_DIR)/tcalc_compiled_test $(TCALC_TEST_DIR)/tcalc_context_test $(TCALC_TEST_DIR)/tcalc_growth_test
	$(call tcalc_check,$(TCALC_TEST_DIR)/tcalc_main_sanitized,standalone core with sanitizers)
	$(call tcalc_plans_check,$(TCALC_TEST_DIR)/tcalc_main_sanitized)
	@$(TCALC_TEST_DIR)/tcalc_successors_test
	@$(TCALC_TEST_DIR)/tcalc_decide_test
	@$(TCALC_TEST_DIR)/tcalc_context_test
	@$(TCALC_TEST_DIR)/tcalc_compiled_test
	@$(TCALC_TEST_DIR)/tcalc_allocation_faults
	@$(TCALC_TEST_DIR)/tcalc_growth_test
	@$(TCALC_TEST_DIR)/tcalc_growth_test step-one

# The comparison of the shortcuts with the full computation fails when it must:
# a runner whose first successor looked up is another state
# (CETTA_MUTATION_TCALC_DERIVED_SUCCESSOR) reports the disagreement, checked and
# sampled; the runner as built counts comparisons of every kind, all agreeing
# (tests/tcalc/shortcuts_comparison.sh).
TCALC_SHORTCUTS_MUTANT = $(TCALC_TEST_DIR)/tcalc_main_derived_successor_mutant
$(TCALC_SHORTCUTS_MUTANT): tests/tcalc/tcalc_main.c $(TCALC_SRC) $(TCALC_UNIT) $(TCALC_HEADERS) $(CHECKED_DEPS) $(TCALC_X86_LINK) $(TCALC_LINK) | $(TCALC_TEST_DIR)
	$(CC) $(TCALC_TEST_CFLAGS) -DCETTA_MUTATION_TCALC_DERIVED_SUCCESSOR $(TCALC_TEST_INCLUDES) $< $(TCALC_SRC) $(CHECKED_SRC) $(TCALC_LINK) \
		$(TCALC_X86_LINK) -o $@

.PHONY: test-tcalc-shortcuts-comparison
SUITE_CORRECTNESS_GATES += test-tcalc-shortcuts-comparison
test-tcalc-shortcuts-comparison: $(TCALC_TEST_DIR)/tcalc_main $(TCALC_SHORTCUTS_MUTANT)
	@sh tests/tcalc/shortcuts_comparison.sh $(TCALC_TEST_DIR)/tcalc_main $(TCALC_SHORTCUTS_MUTANT) $(TCALC_FIXTURES)

# Growth gates (tests/tcalc/tcalc_growth_test.c): the work the core counts
# (unifications, atoms met, atoms held, identity work, indexes held) at a size n
# and at 2n, which separates linear from quadratic growth; a gate fails only on
# the growth class, never on a count, and counts do not depend on time or load.
# test-tcalc-growth holds the gates of step every over a set store, and those
# of the rules' join plans (a keyed chain, a guard decided early, searches
# sharing an index), each beside a degraded variant;
# test-tcalc-growth-step-one the gates of branching programs under step one:
# unchanged atoms shared between states, a branch that takes atoms, a bag's
# copies held as counts, and two orders reaching one state decided without
# reading the store.  Each step-one gate also runs a degraded variant that
# must show the class it rules out.  test-tcalc-core runs both.
$(TCALC_TEST_DIR)/tcalc_growth_test: tests/tcalc/tcalc_growth_test.c $(TCALC_SRC) $(TCALC_UNIT) $(TCALC_HEADERS) $(TCALC_LINK) | $(TCALC_TEST_DIR)
	$(CC) $(TCALC_TEST_CFLAGS) $(TCALC_TEST_INCLUDES) $< $(TCALC_CORE_SRC) native/tcalc/tcalc_syntax.c $(TCALC_LINK) -o $@

.PHONY: test-tcalc-growth test-tcalc-growth-step-one
test-tcalc-growth: $(TCALC_TEST_DIR)/tcalc_growth_test
	@$(TCALC_TEST_DIR)/tcalc_growth_test
test-tcalc-growth-step-one: $(TCALC_TEST_DIR)/tcalc_growth_test
	@$(TCALC_TEST_DIR)/tcalc_growth_test step-one

# Random theories (tests/tcalc/random_theories.py): what a long session answers,
# with the numbers of its terms given out again and declarations added half way,
# is what is answered alone, with the same amount of work.
.PHONY: test-tcalc-random-questions
SUITE_CORRECTNESS_GATES += test-tcalc-random-questions
test-tcalc-random-questions: $(TCALC_TEST_DIR)/tcalc_random_questions tests/tcalc/check_random_questions.py tests/tcalc/random_theories.py
	python3 -B tests/tcalc/check_random_questions.py $< 1 60 $(TCALC_TEST_DIR)/random-questions
	python3 -B tests/tcalc/check_random_questions.py $< 1 60 $(TCALC_TEST_DIR)/random-questions --values

TCALC_CETTA = tests/tcalc/run_cetta.sh $(abspath $(BIN))
test-tcalc: $(BIN)
	$(call tcalc_check,$(TCALC_CETTA),cetta --lang tcalc)
	python3 -B tests/tcalc/check_relation_scopes.py "$(abspath $(BIN))"
	@sh tests/tcalc/notations.sh $(abspath $(BIN)) $(TCALC_TEST_DIR)/notations
	@for lane in he petta; do \
	for gc in "" "CETTA_GC=1 CETTA_GC_BUDGET_MB=1"; do \
		out=$$(env $$gc $(abspath $(BIN)) --lang $$lane tests/tcalc/module.metta 2>&1) || true; \
		if [ "$$out" != "$$(cat tests/tcalc/module.$$lane.expected)" ]; then \
			echo "FAIL: tcalc module from MeTTa ($$lane, $${gc:-ordinary GC})"; \
			printf '%s\n' "$$out" | diff tests/tcalc/module.$$lane.expected - | head -20; exit 1; \
		fi; \
	done; \
	done; \
	echo "PASS: tcalc module from MeTTa (he, petta; ordinary/forced GC): load, outcomes, step, query, refusals"

# The fixtures again under --space-engine native (tcalc_space.c): each prints
# exactly its .expected, explored-state counts included, its atoms in a native
# CeTTa space where that space holds the run and in tcalc's own store otherwise.
.PHONY: test-tcalc-space
test-tcalc: test-tcalc-space
test-tcalc-space: $(BIN)
	@sh tests/tcalc/space_fixtures.sh $(abspath $(BIN)) $(TCALC_FIXTURES)

# This executable exercises native scoped substitution with the decision
# solver and the query engine absent, including their headers.
TCALC_CAPTURE_TEST := $(TCALC_TEST_DIR)/scoped-capture
$(TCALC_CAPTURE_TEST): tests/tcalc/scoped_capture.c $(TCALC_CORE) native/tcalc/tcalc_binder.c native/tcalc/tcalc_derivation.c $(TCALC_UNIT) $(TCALC_HEADERS) | $(TCALC_TEST_DIR)
	$(CC) $(TCALC_TEST_CFLAGS) -Inative/tcalc -ffunction-sections -fdata-sections -Wl,--gc-sections \
		$< $(TCALC_CORE) native/tcalc/tcalc_binder.c native/tcalc/tcalc_derivation.c -o $@
.PHONY: test-tcalc-scoped-capture
test-tcalc-scoped-capture: $(TCALC_CAPTURE_TEST)
	$(TCALC_CAPTURE_TEST)
test-tcalc-higher-order: test-tcalc-scoped-capture

.PHONY: test-tcalc-higher-order
test-tcalc: test-tcalc-higher-order
test-tcalc-higher-order: $(BIN) $(TCALC_TEST_DIR)/tcalc_main $(TCALC_TEST_DIR)/tcalc_context_test
	$(TCALC_TEST_DIR)/tcalc_context_test
	sh tests/tcalc/higher_order/run.sh $(abspath $(BIN)) $(abspath $(TCALC_TEST_DIR)/tcalc_main)

.PHONY: test-tcalc-asan
test-tcalc-asan:
	@$(MAKE) -s BUILD=core ENABLE_SANITIZERS=1 SANITIZERS=address,undefined \
		CETTA_PROVENANCE_ASSERT=1 ENABLE_CPYTHON=0 ENABLE_LIB_PROLOG=0 \
		ASAN_REPEATABLE=1 test-tcalc

# backend x86-flat decides each flat fixture as the C core does: the same
# output, but for the backend the interpretation names.
TCALC_FLAT_FIXTURES = $(addprefix tests/tcalc/,token_race dining_philosophers petri_buffer \
	transitive_closure gamma_max swap two_tokens_every renamed_copy stale_read cycle vanish \
	flat_identical_atoms rule110_flat)
define tcalc_x86_differential
	@set -eu; failures=0; \
	for f in $(TCALC_FLAT_FIXTURES); do \
		c=$$($(1) 'step=one' "$$f.tcalc" 2>&1) || true; \
		x=$$($(1) 'step=one;backend=x86-flat' "$$f.tcalc" 2>&1 | sed 's/(backend x86-flat)/(backend c)/') || true; \
		if [ "$$c" != "$$x" ]; then echo "FAIL: $$f.tcalc ($(2))"; echo "c:"; echo "$$c"; echo "x86-flat:"; echo "$$x"; \
			failures=$$((failures + 1)); fi; \
	done; \
	[ $$failures -eq 0 ]; \
	echo "PASS: backend x86-flat decides as the C core ($(2)): $(words $(TCALC_FLAT_FIXTURES))"
endef

.PHONY: test-tcalc-x86 tcalc-x86-check tcalc-x86-sync
test-tcalc-x86: $(TCALC_TEST_DIR)/tcalc_main_sanitized $(BIN)
	$(call tcalc_x86_differential,$(TCALC_TEST_DIR)/tcalc_main_sanitized,standalone core with sanitizers)
	$(call tcalc_x86_differential,$(TCALC_CETTA),cetta --lang tcalc)

# Each function of the image, as linked into cetta, has exactly its bytes in
# ordinary_flat_cesta_linked.text (offsets from the runtime image).
tcalc-x86-check: $(BIN)
	@set -eu; for spec in flat_fire:0:211 ordinary_flat_pack:211:530 \
		ordinary_flat_adapter:741:704 ordinary_flat_failure:1445:2; do \
		fn=$${spec%%:*}; rest=$${spec#*:}; skip=$${rest%%:*}; count=$${rest#*:}; \
		linked=$$(objdump -d --disassemble="$$fn" $(BIN) | awk -F'\t' '/^ *[0-9a-f]+:\t/ { n = split($$2, b, " "); for (i = 1; i <= n; i++) printf "%s ", b[i] }'); \
		proved=$$(dd if=$(TCALC_X86_DIR)/ordinary_flat_cesta_linked.text bs=1 skip=$$skip count=$$count 2>/dev/null | od -An -tx1 -v | tr -s ' \n' ' ' | sed 's/^ //'); \
		[ "$$linked" = "$$proved" ] || { echo "FAIL: $$fn: the linked bytes differ from the image"; exit 1; }; \
		echo "$$fn: $$count bytes as in the image"; \
	done

# The control links just the four images for which we have full sets of
# external proof inputs. The host executable also contains the HO companion.
ifeq ($(shell uname -m),x86_64)
TCALC_IMAGE_TESTS = test-tcalc-vericore
TCALC_STRICT_TEST := $(TCALC_TEST_DIR)/vericore
$(TCALC_STRICT_TEST): tests/tcalc/vericore.c $(TCALC_TABLE) $(TCALC_REF_BUILD_DIR)/tcalc_solver.o \
		$(addprefix $(TCALC_REF_BUILD_DIR)/tcalc_x86_,core.o ext.o queries.o eq.o)
	@mkdir -p $(@D)
	$(CC) -std=c11 -O2 -Wall -Wextra -Werror -I$(TCALC_REF_DIR) $(TCALC_TABLE_CFLAGS) $^ -o $@

.PHONY: test-tcalc-vericore
test-tcalc-vericore: tcalc-x86-check $(TCALC_STRICT_TEST) $(TCALC_TEST_DIR)/tcalc_context_test tools/check_tcalc_images.py tests/tcalc/higher_order/admission.tcalc
	python3 -B tools/check_tcalc_images.py "$(BIN)"
	python3 -B tools/check_tcalc_images.py --four-only "$(TCALC_STRICT_TEST)"
	TCALC_REF_BACKEND=vericore $(TCALC_STRICT_TEST)
	TCALC_REF_BACKEND=x86 $(TCALC_TEST_DIR)/tcalc_context_test
	TCALC_REF_BACKEND=checked $(TCALC_TEST_DIR)/tcalc_context_test
	@set -eu; output=$$(TCALC_REF_BACKEND=vericore "$(abspath $(BIN))" --lang tcalc --space-engine native tests/tcalc/higher_order/admission.tcalc); \
	results=$$(printf '%s\n' "$$output" | grep -E '^\((fired|queried|published) '); \
	expected=$$(printf '%s\n' '(fired submit refused)' '(queried visible refused)' \
		'(published (Result Key (y. y)))' '(fired submit published)' \
		'(queried visible answered)' '(fired submit refused)'); \
	if [ "$$results" != "$$expected" ]; then echo "$$output" >&2; exit 1; fi; \
	echo 'PASS: scoped admission rejects capture, accepts renaming and consumes the source once'
test-tcalc: test-tcalc-vericore
endif

# Copies the image one way from the compiled artifacts; a copy whose checksum
# differs from its source is refused.
tcalc-x86-sync:
	@test -n "$(TCALC_COMPILED)" || { echo "Set TCALC_COMPILED to the compiled tcalc artifacts" >&2; exit 1; }
	@set -eu; for f in ordinary_flat_cesta_runtime.S ordinary_flat_cesta_linked.text build-cesta/ordinary_flat_cesta.h; do \
		cp "$(TCALC_COMPILED)/$$f" "$(TCALC_X86_DIR)/$$(basename $$f)"; \
		[ "$$(sha256sum < "$(TCALC_COMPILED)/$$f")" = "$$(sha256sum < "$(TCALC_X86_DIR)/$$(basename $$f)")" ] || \
			{ echo "checksum mismatch on $$f"; exit 1; }; \
	done; echo "copied; update the sha256 lines of $(TCALC_X86_DIR)/SOURCES"

# The shared axes of the transform step (lib/transform_axes.data) are generated
# by mk/transform_axes.mk, since they are the transform step's, not tcalc's.

# Regenerating the Cesta-declared headers needs the Cesta tool; building them
# does not.  The check regenerates them aside and compares the bytes.  The
# order in which a match is decided is the protocol of Fire.module, exported
# with its plan to tcalc_fire.generated.h; protocol verify checks both.
TCALC_EXPORTS = tcalc_lists tcalc_axes_enums tcalc_axes_names
TCALC_PROTOCOL = cd native/tcalc && $(CESTA) protocol
.PHONY: tcalc-regenerate check-tcalc-generated
tcalc-regenerate: $(CESTA)
	@set -eu; for n in $(TCALC_EXPORTS); do \
		(cd native/tcalc && $(CESTA) export-header $$n.export -o $$n.generated.h); \
	done; \
	($(TCALC_PROTOCOL) plan Fire.module Protocols -o tcalc_fire.plan); \
	($(TCALC_PROTOCOL) export Fire.module Protocols -o tcalc_fire.generated.h --plan tcalc_fire.plan); \
	echo "wrote $(foreach n,$(TCALC_EXPORTS) tcalc_fire,native/tcalc/$(n).generated.h) native/tcalc/tcalc_fire.plan"
check-tcalc-generated: $(CESTA)
	@set -eu; work=$$(mktemp -d $(CURDIR)/runtime/tcalc-generated.XXXXXX); trap 'rm -rf "$$work"' EXIT; \
	for n in $(TCALC_EXPORTS); do \
		(cd native/tcalc && $(CESTA) export-header $$n.export -o "$$work/$$n.generated.h"); \
		cmp -s "$$work/$$n.generated.h" native/tcalc/$$n.generated.h || \
			{ echo "FAIL: native/tcalc/$$n.generated.h is not what $$n.export generates"; exit 1; }; \
	done; \
	($(TCALC_PROTOCOL) verify Fire.module Protocols -o tcalc_fire.generated.h --plan tcalc_fire.plan) || \
		{ echo "FAIL: native/tcalc/tcalc_fire.generated.h or tcalc_fire.plan is not what Fire.module generates"; exit 1; }; \
	($(TCALC_OWNERSHIP) -o "$$work/tcalc_core.export.c" --plan "$$work/tcalc_core.plan" $(TCALC_OWNERSHIP_FLAGS)) || \
		{ echo "FAIL: Cesta's ownership check refuses native/tcalc/tcalc_core.cesta"; exit 1; }; \
	cmp -s "$$work/tcalc_core.export.c" $(TCALC_CORE) || \
		{ echo "FAIL: $(TCALC_CORE) is not what tcalc_core.cesta exports"; exit 1; }; \
	python3 tools/check_tcalc_ownership_coverage.py "$$work/tcalc_core.plan"; \
	echo "PASS: tcalc's generated headers, its firing protocol and its ownership-checked export regenerate byte for byte"

# Rule modules read as tcalc programs by demand (lib/tcalc_modules.metta, docs/tcalc.md section
# 10): readings, refusals, and rulec's compiled modules against the reading (the lambda client on
# its cases, the Megalodon kernel on calls captured from mgmodule); and GSLT modules compiled to
# transform programs by their steps modulo their equations (lib/tcalc_gslt.metta, section 11):
# the runs of tests/tcalc/modules/gslt and its refusals.  The reading of the Megalodon
# kernel is checked in (tests/tcalc/modules/megalodon_kernel.tcalc), since its module is not in
# this tree (docs/megalodon.txt says where its text is); tcalc-modules-regenerate
# MEGALODON_MODULE=<path to MegalodonKernel.module> makes it again, and its first line names the
# module's SHA-256, which is mgmodule's too.
# Instance selection and speculative publication on live PeTTa spaces.
.PHONY: test-tcalc-control-effects test-tcalc-control-schemas
test-tcalc: test-tcalc-control-effects
test-tcalc-control-effects: $(BIN)
	@set -eu; mkdir -p "$(TCALC_TEST_DIR)"; for workers in 1 4; do \
		out="$(TCALC_TEST_DIR)/control-effects-$$workers.out"; \
		$(abspath $(BIN)) --num-threads $$workers --lang petta tests/petta/tcalc_control_effects.metta > "$$out"; \
		diff -u tests/petta/tcalc_control_effects.expected "$$out"; \
	done
	@python3 tests/support/check_tcalc_control_effects.py $(abspath $(BIN))

.PHONY: test-tcalc-resumable
test-tcalc-control-effects: test-tcalc-resumable
test-tcalc-resumable: $(BIN)
	@set -eu; mkdir -p "$(TCALC_TEST_DIR)"; for workers in 1 4; do \
		out="$(TCALC_TEST_DIR)/control-resumable-$$workers.out"; \
		$(abspath $(BIN)) --num-threads $$workers --lang petta tests/petta/tcalc_control_resumable.metta > "$$out"; \
		diff -u tests/petta/tcalc_control_resumable.expected "$$out"; \
	done
	@python3 tests/support/check_tcalc_suspended_publication.py $(abspath $(BIN))

.PHONY: test-tcalc-occurrence-answers
test-tcalc-occurrence-answers: $(BIN)
	@mkdir -p "$(TCALC_TEST_DIR)"
	@$(abspath $(BIN)) tests/tcalc/modules/occurrences/answers.metta > "$(TCALC_TEST_DIR)/occurrence-answers.out"
	@diff -u tests/tcalc/modules/occurrences/answers.expected "$(TCALC_TEST_DIR)/occurrence-answers.out"
	@$(abspath $(BIN)) tests/tcalc/modules/occurrences/query-witnesses.metta > "$(TCALC_TEST_DIR)/query-witnesses.out"
	@diff -u tests/tcalc/modules/occurrences/query-witnesses.expected "$(TCALC_TEST_DIR)/query-witnesses.out"
	@$(abspath $(BIN)) tests/tcalc/modules/occurrences/space-answers.metta > "$(TCALC_TEST_DIR)/space-answers.out"
	@diff -u tests/tcalc/modules/occurrences/space-answers.expected "$(TCALC_TEST_DIR)/space-answers.out"
	@$(abspath $(BIN)) tests/tcalc/modules/occurrences/dispatch-budget.metta > "$(TCALC_TEST_DIR)/dispatch-budget.out"
	@diff -u tests/tcalc/modules/occurrences/dispatch-budget.expected "$(TCALC_TEST_DIR)/dispatch-budget.out"

.PHONY: test-tcalc-cek test-tcalc-cek-must
test-tcalc-cek: $(BIN)
	@sh tests/tcalc/modules/cek/run.sh $(abspath $(BIN)) $(abspath $(TCALC_TEST_DIR))/cek

test-tcalc-cek-must: $(BIN)
	@mkdir -p "$(TCALC_TEST_DIR)"
	@$(abspath $(BIN)) tests/tcalc/modules/must/queries.metta > "$(TCALC_TEST_DIR)/cek-must.out"
	@diff -u tests/tcalc/modules/must/queries.expected "$(TCALC_TEST_DIR)/cek-must.out"

test-tcalc-modules: test-tcalc-cek test-tcalc-cek-must
test-tcalc-modules: test-tcalc-occurrence-answers
test-tcalc-modules: test-tcalc-control-schemas
test-tcalc-control-schemas: $(BIN)
	@sh tests/tcalc/modules/control/run.sh $(abspath $(BIN))
	@mkdir -p "$(TCALC_TEST_DIR)"
	@$(abspath $(BIN)) --lang petta tests/tcalc/control_publication.metta > "$(TCALC_TEST_DIR)/control-publication.out"
	@diff -u tests/tcalc/control_publication.expected "$(TCALC_TEST_DIR)/control-publication.out"

# A question about a collection with an unknown rest against the answers for every small value of it.
.PHONY: test-tcalc-unknown-rests
test-tcalc-modules: test-tcalc-unknown-rests
test-tcalc-unknown-rests: $(BIN)
	@mkdir -p "$(TCALC_TEST_DIR)"
	@$(abspath $(BIN)) --lang petta --no-results tests/tcalc/unknown_rests.metta > "$(TCALC_TEST_DIR)/unknown-rests.out"
	@diff -u tests/tcalc/unknown_rests.expected "$(TCALC_TEST_DIR)/unknown-rests.out"
	@python3 -B tests/tcalc/check_unknown_rests.py "$(abspath $(BIN))" petta 1 20 "$(TCALC_TEST_DIR)/unknown-rests"

# A carrier with a unit but without flattening: its answers, and the maps from and to it.
.PHONY: test-tcalc-carrier-units
test-tcalc-modules: test-tcalc-carrier-units
test-tcalc-carrier-units: $(BIN)
	@mkdir -p "$(TCALC_TEST_DIR)"
	@$(abspath $(BIN)) --lang petta --no-results tests/tcalc/carrier_units.metta > "$(TCALC_TEST_DIR)/carrier-units.out"
	@diff -u tests/tcalc/carrier_units.expected "$(TCALC_TEST_DIR)/carrier-units.out"

# A value that only the result of a rule names: a claim about one step settles it.
.PHONY: test-tcalc-asked-results
test-tcalc-modules: test-tcalc-asked-results
test-tcalc-asked-results: $(BIN)
	@mkdir -p "$(TCALC_TEST_DIR)"
	@$(abspath $(BIN)) --lang petta --no-results tests/tcalc/asked_results.metta > "$(TCALC_TEST_DIR)/asked-results.out"
	@diff -u tests/tcalc/asked_results.expected "$(TCALC_TEST_DIR)/asked-results.out"

# Maps between rules that leave the rest of a collection open.
.PHONY: test-tcalc-rest-maps
test-tcalc-modules: test-tcalc-rest-maps
test-tcalc-rest-maps: $(BIN)
	@mkdir -p "$(TCALC_TEST_DIR)"
	@$(abspath $(BIN)) --lang petta --no-results tests/tcalc/rest_maps.metta > "$(TCALC_TEST_DIR)/rest-maps.out"
	@diff -u tests/tcalc/rest_maps.expected "$(TCALC_TEST_DIR)/rest-maps.out"

# An inequality between collections with an open rest, in a rule.
.PHONY: test-tcalc-apart-open-rest
test-tcalc-modules: test-tcalc-apart-open-rest
test-tcalc-apart-open-rest: $(BIN)
	@mkdir -p "$(TCALC_TEST_DIR)"
	@$(abspath $(BIN)) --lang petta tests/petta/tcalc_apart_open_rest_rewrite.metta > "$(TCALC_TEST_DIR)/apart-open-rest.out"
	@diff -u tests/petta/tcalc_apart_open_rest_rewrite.expected "$(TCALC_TEST_DIR)/apart-open-rest.out"

# Four small uses: a vote, a check for double votes, a library that grows, and
# secrets. Each has a wrong variant that has to be noticed.
TCALC_USES = voting double_votes growing_library secrets
.PHONY: test-tcalc-uses
test-tcalc-modules: test-tcalc-uses
test-tcalc-uses: $(BIN)
	@mkdir -p "$(TCALC_TEST_DIR)"
	@set -e; for use in $(TCALC_USES); do \
		$(abspath $(BIN)) --lang petta examples/tcalc_$$use.metta > "$(TCALC_TEST_DIR)/use-$$use.out"; \
		diff -u examples/tcalc_$$use.expected "$(TCALC_TEST_DIR)/use-$$use.out"; \
	done

# Several premises about each member of a collection, and the proofs of them.
.PHONY: test-tcalc-member-premises
test-tcalc-modules: test-tcalc-member-premises
test-tcalc-member-premises: $(BIN)
	@mkdir -p "$(TCALC_TEST_DIR)"
	@$(abspath $(BIN)) --lang petta --no-results tests/tcalc/member_premises.metta > "$(TCALC_TEST_DIR)/member-premises.out"
	@diff -u tests/tcalc/member_premises.expected "$(TCALC_TEST_DIR)/member-premises.out"

.PHONY: test-tcalc-compiler-layers
test-tcalc-modules: test-tcalc-compiler-layers
test-tcalc-compiler-layers: $(BIN)
	@python3 tools/library_spelling.py lib/lib_ast.metta lib/petta/lib_ast.metta --check
	@python3 tests/ast/test_lib_ast.py --cetta $(abspath $(BIN)) --skip-bench
	@python3 tests/tcalc/check_compiler_layers.py $(abspath $(BIN))

.PHONY: test-tcalc-replacement-in-extended
test-tcalc-modules: test-tcalc-replacement-in-extended
test-tcalc-replacement-in-extended: $(BIN)
	@mkdir -p "$(TCALC_TEST_DIR)"
	@set -e; for language in petta he; do for profile in "" "--profile extended"; do \
		$(abspath $(BIN)) --lang $$language $$profile --no-results tests/tcalc/replacement_in_extended.metta \
			> "$(TCALC_TEST_DIR)/replacement-in-extended.out"; \
		diff -u tests/tcalc/replacement_in_extended.expected "$(TCALC_TEST_DIR)/replacement-in-extended.out"; \
	done; done

.PHONY: test-tcalc-judgments-with-proofs
test-tcalc-modules: test-tcalc-judgments-with-proofs
test-tcalc-judgments-with-proofs: $(BIN)
	@python3 tests/tcalc/check_judgments_with_proofs.py $(abspath $(BIN)) "$(TCALC_TEST_DIR)/judgments-with-proofs" \
		$(if $(strip $(METTAPEDIA_LEAN_ROOT)),--modules "$(TCALC_GSLT_SOURCE)/module")

.PHONY: test-tcalc-modules tcalc-modules-regenerate
test-tcalc-modules: $(BIN)
	@sh tests/tcalc/modules/run.sh $(abspath $(BIN)) $(abspath $(TCALC_TEST_DIR))/modules
tcalc-modules-regenerate: $(BIN)
	@set -eu; test -n "$(MEGALODON_MODULE)" || { echo "give MEGALODON_MODULE=<path to MegalodonKernel.module>"; exit 1; }; \
	work=$$(mktemp -d $(CURDIR)/runtime/tcalc-modules.XXXXXX); \
	printf '!(import! &self "%s/lib/tcalc_modules.metta")\n!(tcalc:module-write "%s" "Kernel" "%s/reading.tcalc")\n' \
		"$(CURDIR)" "$(abspath $(MEGALODON_MODULE))" "$$work" > "$$work/regenerate.metta"; \
	answer=$$($(abspath $(BIN)) "$$work/regenerate.metta" | tail -1); \
	case "$$answer" in "(tcalc:module-written "*) ;; *) echo "FAIL: $$answer"; exit 1 ;; esac; \
	{ printf '; source-digest %s\n' \
		"$$(sha256sum "$(MEGALODON_MODULE)" | cut -d' ' -f1)"; cat "$$work/reading.tcalc"; } > tests/tcalc/modules/megalodon_kernel.tcalc; \
	rm -f "$$work/regenerate.metta" "$$work/reading.tcalc"; rmdir "$$work"; \
	echo "wrote tests/tcalc/modules/megalodon_kernel.tcalc"

# The bundled providers have their own issuer ABI. A caller can supply
# an explicit archive, or use the versioned loader on other platforms.
override TCALC_GUEST_ROOT := native/tcalc/guests
GUEST_CFLAGS ?= -O2 -std=gnu11 -Wall -Wextra $(WERROR_FLAG)
TCALC_GUEST_CPPFLAGS = $(if $(filter command,$(origin CPPFLAGS)),$(CPPFLAGS))

.PHONY: check-tcalc-guest-abi
check-tcalc-guest-abi: $(CESTA_CHECKER) $(BUILD_CONFIG_HEADER)
	python3 -B tools/check_tcalc_guest_abi.py --cesta "$(CESTA_CHECKER)" --cc "$(CESTA_NATIVE_CC)" \
		--lock native/tcalc/tc_guest.lock native/tcalc/tc_guest.h -- $(CPPFLAGS) $(CFLAGS)
	@for provider in TC_DK_EMBEDDED TC_MG_EMBEDDED; do \
		python3 -B tools/check_tcalc_guest_abi.py --cesta "$(CESTA_CHECKER)" --cc "$(CESTA_NATIVE_CC)" \
			--lock native/tcalc/tc_guest.lock --directory "$(TCALC_GUEST_ROOT)" "$(TCALC_GUEST_ROOT)/tc_guest.h" -- \
			$(TCALC_GUEST_CPPFLAGS) $(GUEST_CFLAGS) -fPIC -D"$$provider" || exit $$?; \
	done

ifneq ($(strip $(TCALC_GUEST_ARCHIVE)),)
BRIDGE_DEPS += $(TCALC_GUEST_ARCHIVE)
BRIDGE_LDFLAGS += $(TCALC_GUEST_ARCHIVE)
else ifeq ($(shell uname -m),x86_64)
# A provider compiled with different flags or from a different checkout has
# its own object directory, even when the public header still matches.
TCALC_GUEST_BUILD_ID := $(shell printf '%s\0' '$(CESTA_TARGET_ID)' \
	'$(subst ','"'"',$(abspath $(TCALC_GUEST_ROOT)))' \
	'$(subst ','"'"',$(TCALC_GUEST_CPPFLAGS))' '$(subst ','"'"',$(GUEST_CFLAGS))' | sha256sum | cut -c1-20)
TCALC_GUEST_BUILD := $(abspath runtime/tcalc/guest-providers-$(TCALC_GUEST_BUILD_ID))
TCALC_HOST_GUEST_ARCHIVE := $(TCALC_GUEST_BUILD)/libtcalc_guests.a
TCALC_HOST_GUEST_INPUTS := $(addprefix $(TCALC_GUEST_ROOT)/,guest-providers.mk tcalc.c tcalc.h tc_guest.h dk_guest.h tc_stack_guard.h \
  mg_tcalc.c mg_live.inc mg_state.inc mg_provider.inc mg_content.inc mg_index.inc mg_setmm_types.inc tc_sha256.h \
  dk_tcalc.c dk_live.inc dk_state.inc dk_provider.inc dk_rule_equality.inc dk_rule_obligations.inc compiled/ordinary_flat_cesta_runtime.S \
  compiled/ordinary_flat_cesta_linked.text compiled/ordinary_flat_cesta.h compiled/ordinary_flat_adapter.h tisa/tc_theory_inspect.h)
$(TCALC_HOST_GUEST_ARCHIVE): export GUEST_CFLAGS := $(GUEST_CFLAGS)
$(TCALC_HOST_GUEST_ARCHIVE): $(TCALC_HOST_GUEST_INPUTS) native/tcalc/tc_guest.h $(TCALC_VENDOR_LOCK) | check-tcalc-vendor
	cmp native/tcalc/tc_guest.h $(TCALC_GUEST_ROOT)/tc_guest.h
	$(MAKE) -C $(TCALC_GUEST_ROOT) -f guest-providers.mk CC="$(CESTA_NATIVE_CC)" \
		$(if $(filter command,$(origin CPPFLAGS)),,CPPFLAGS=) GUEST_BUILD="$(TCALC_GUEST_BUILD)" "$@"
BRIDGE_DEPS += $(TCALC_HOST_GUEST_ARCHIVE)
BRIDGE_LDFLAGS += $(TCALC_HOST_GUEST_ARCHIVE)
else
SRC += native/tcalc/guest_provider_loader.c
endif
TCALC_TEST_DIALECTS = $(if $(filter 0,$(ENABLE_LANG_PRIME)),--language petta --language he)
STOCK_DEDUKTI ?= dk
STOCK_MEGALODON ?= megalodon
.PHONY: test-tcalc-live-guests test-tcalc-dedukti-source test-tcalc-hotg-source
test-tcalc-hotg-source: $(BIN)
	python3 tests/tcalc/test_hotg_source.py --cetta "$(BIN)" --stock-megalodon "$(STOCK_MEGALODON)" $(TCALC_TEST_DIALECTS)

test-tcalc-dedukti-source: $(BIN)
	python3 tests/tcalc/test_dedukti_source.py --cetta "$(BIN)" --stock-dk "$(STOCK_DEDUKTI)" \
		$(TCALC_TEST_DIALECTS) $(if $(DEDUKTI_EXAMPLES),--upstream-examples "$(DEDUKTI_EXAMPLES)")

test-tcalc-live-guests: $(BIN)
	python3 tests/tcalc/test_live_guests.py --cetta "$(BIN)" --tcalc "$(TCALC_GUEST_ROOT)" $(TCALC_TEST_DIALECTS)

# Inspect the actual configuration, including the Lean archive and the
# private guest link. Development comparisons build the pinned call source
# separately. The production inventory does not require that file.
.PHONY: audit-transform-link
audit-transform-link: $(BIN) tools/transform_link.py
	@python3 -B tools/transform_link.py "$(BIN)" --solver $(TCALC_SOLVER) \
		--guests $(TCALC_HOST_GUEST_ARCHIVE) $(TCALC_GUEST_ARCHIVE) \
		--services $(TCALC_INFERENCE) $(filter native/tcalc/tcalc_scoped.% native/tcalc/tcalc_binder.%,$(CONFIG_BIN_OBJ)) \
		--objects $(CONFIG_BIN_OBJ) $(LEAN_SHARED_ARCHIVE)

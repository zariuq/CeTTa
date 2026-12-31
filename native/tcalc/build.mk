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
$(addprefix $(TCALC_REF_BUILD_DIR)/,tcalc_solver.o tcalc_premises.o): $(TCALC_REF_BUILD_DIR)/%.o: native/tcalc/%.c | $(TCALC_REF_BUILD_DIR)
	$(CC) $(TCALC_PIC_CFLAGS) -std=c11 -O2 -Wall -Wextra $(WERROR_FLAG) -MMD -MP -c $< -o $@

# A decision that nests too deeply for the stack of its caller runs on a thread of its own.
TCALC_DEEP_CALL := $(TCALC_REF_BUILD_DIR)/deep_call.o
$(TCALC_DEEP_CALL): src/deep_call.c native/tcalc/build.mk | $(TCALC_REF_BUILD_DIR)
	$(CC) $(TCALC_PIC_CFLAGS) -std=c11 -O2 -Wall -Wextra $(WERROR_FLAG) -MMD -MP -c $< -o $@
-include $(addprefix $(TCALC_REF_BUILD_DIR)/,tcalc_solver.d tcalc_premises.d deep_call.d)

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
$(TCALC_INFERENCE): native/tcalc/tcalc_inference.c native/tcalc/tcalc_frontier.h native/mam/cetta_mam_spine_order.h \
		native/tcalc/tcalc_replay.inc native/tcalc/tcalc_admission.inc native/tcalc/tcalc_subqueries.inc \
		native/tcalc/tcalc_contexts.h native/tcalc/tcalc_contexts.inc native/tcalc/tcalc_questions.inc native/tcalc/tcalc_turns.inc \
		native/tcalc/tcalc_numbers.h native/tcalc/tcalc_names.h native/tcalc/tcalc_dependencies.inc native/tcalc/tcalc_kept.inc \
		native/tcalc/tcalc_closed.h native/tcalc/tcalc_frame_values.inc native/tcalc/tcalc_stack.inc \
		native/tcalc/tcalc_unknowns.inc native/tcalc/tcalc_stack_drops.inc \
		native/tcalc/build.mk $(TCALC_VENDOR_LOCK) | check-tcalc-vendor
	@mkdir -p $(@D)
	$(CC) $(TCALC_PIC_CFLAGS) -std=c11 -O2 -Wall -Wextra $(WERROR_FLAG) -I$(TCALC_REF_DIR) -MMD -MP -c $< -o $@
-include $(TCALC_INFERENCE:.o=.d)
TCALC_LINK = $(TCALC_INFERENCE) $(TCALC_SOLVER) $(TCALC_DEEP_CALL)
# What a program needs beside the solver's objects to link it without the rest of the calculus.
TCALC_TABLE = $(TCALC_CORE) native/tcalc/tcalc_memory.c native/tcalc/tcalc_digits.c native/tcalc/tcalc_binder.c native/tcalc/tcalc_derivation.c native/tcalc/tcalc_reflection.c native/tcalc/tcalc_formation.c
TCALC_TABLE_CFLAGS = -D_POSIX_C_SOURCE=200809L -Inative/tcalc -ffunction-sections -fdata-sections -Wl,--gc-sections
# The solver needs the table of the core, so a program that uses neither must link without both: its
# objects are members of an archive. Its machine code needs nothing and is named weakly, which
# fetches no member.
TCALC_ARCHIVE := runtime/tcalc/libtransform.$(BUILD_OBJ_TAG).a
$(TCALC_ARCHIVE): $(TCALC_LINK) native/tcalc/build.mk
	@set -eu; work=$$(mktemp -d "$(@D)/.archive.XXXXXX"); trap 'rm -rf "$$work"' EXIT; \
	$(AR) rcs "$$work/archive" $(filter-out $(TCALC_SOLVER_IMAGES),$(TCALC_LINK)); mv "$$work/archive" "$@"
LDFLAGS += $(TCALC_ARCHIVE) $(TCALC_SOLVER_IMAGES)
BRIDGE_DEPS += $(TCALC_ARCHIVE)

TCALC_CORE_SRC = $(TCALC_CORE) $(addprefix native/tcalc/,tcalc_memory.c tcalc_digits.c tcalc_natural.c tcalc_binder.c tcalc_reflection.c tcalc_actions.c tcalc_scoped.c tcalc_collection.c tcalc_formation.c tcalc_enumeration.c tcalc_context.c tcalc_derivation.c tcalc_numbers.c tcalc_names.c tcalc_closed.c tcalc_conclusions.c tcalc_construct.c tcalc_proofs.c tcalc_prove.c tcalc_functional.c tcalc_pool.c tcalc_qdag.c)
TCALC_SRC = $(TCALC_CORE_SRC) $(addprefix native/tcalc/,tcalc_syntax.c tcalc_notation.c tcalc_cli.c tcalc_parallel.c tcalc_x86.c tcalc_compiled.c tcalc_binary.c)
TCALC_REF_CLIENTS := $(addprefix native/tcalc/,tcalc_scoped tcalc_syntax tcalc_proofs)
$(foreach tag,.o .stage0.o .runtime-stats.o,$(addsuffix .$(BUILD_OBJ_TAG)$(tag),$(TCALC_REF_CLIENTS))): $(TCALC_VENDOR_LOCK)
native/tcalc/tcalc_scoped.%.o: CFLAGS += -I$(TCALC_REF_DIR)
native/tcalc/tcalc_syntax.%.o native/tcalc/tcalc_proofs.%.o: CFLAGS += -I$(TCALC_REF_DIR)
native/tcalc/tcalc_syntax.%.o: native/tcalc/tcalc_judgments.inc native/tcalc/tcalc_computed.inc native/tcalc/tcalc_natural.h native/tcalc/tcalc_sessions.inc native/tcalc/tcalc_typed.inc native/tcalc/tcalc_certificates.inc native/tcalc/tcalc_judgment_names.inc native/tcalc/tcalc_frontier.h native/tcalc/tcalc_contexts.h native/tcalc/tcalc_numbers.h native/tcalc/tcalc_names.h native/tcalc/tcalc_conclusions.h native/tcalc/tcalc_construct.h native/tcalc/tcalc_closed.h
TCALC_PLACE_HEADERS := native/mam/cetta_mam_place.h native/mam/cetta_mam_place_env.h
TCALC_READER_HEADERS := $(TCALC_PLACE_HEADERS) native/mam/cetta_mam_decimal.h native/tcalc/tcalc_finite_parameters.inc
native/tcalc/tcalc_syntax.%.o: $(TCALC_REF_DIR)/tcalc_binder_name.h $(TCALC_READER_HEADERS)
TCALC_OWNERSHIP = cd native/tcalc && $(CESTA) export-c --std=c11 tcalc_core.cesta
TCALC_OWNERSHIP_FLAGS = -- -I. -D_POSIX_C_SOURCE=200809L
# The MeTTa module, its proof guest sessions, and native CeTTa spaces link into the host.
SRC += $(TCALC_SRC) native/tcalc/tcalc_cetta_module.c native/tcalc/guest_session.c native/megalodon/mg_live_guest.c native/tcalc/guest_manifest.c native/tcalc/tcalc_space.c
# Kernels of region words, compiled and run within a program.
SRC += native/tcalc/words/lower.c native/tcalc/words/kernel_value.c
native/tcalc/words/lower.%.o native/tcalc/words/kernel_value.%.o: CFLAGS += -Inative/tcalc -Inative/tcalc/tisa

# Pinned starting theories use the JSON value reader in every build.
ifeq ($(ENABLE_JSON_GSLT),0)
SRC += native/json_direct_v1.c
endif

TCALC_HEADERS = $(addprefix native/tcalc/,tcalc_functional.h tcalc_core.h tcalc_find.h tcalc_flat_layout.h tcalc_records.h tcalc_term_facts.h tcalc_syntax.h tcalc_notation.h tcalc_actions.h \
	tcalc_cli.h tcalc_x86.h tcalc_proofs.h tcalc_compiled.h tcalc_digits.h tcalc_natural.h tcalc_binder.h tcalc_spelling.inc tcalc_term_memo.h tcalc_memory.h tcalc_scoped.h tcalc_collection.h tcalc_formation.h tcalc_context.h tcalc_derivation.h tcalc_numbers.h tcalc_names.h tcalc_conclusions.h tcalc_construct.h tcalc_frontier.h tcalc_judgments.inc tcalc_computed.inc tcalc_sessions.inc tcalc_typed.inc tcalc_certificates.inc tcalc_judgment_names.inc tcalc_relation_calls.inc tcalc_presentations.inc tcalc_domains.inc tcalc_pool.h tcalc_qdag.h tcalc_cursor.h tcalc_binary.h x86/ordinary_flat_cesta.h \
	tcalc_finite_parameters.inc tcalc_lists.generated.h tcalc_axes_enums.generated.h tcalc_axes_names.generated.h \
	tcalc_fire.generated.h) \
	src/runner.h src/generated/runner_axes.generated.h src/generated/runner_lists.generated.h \
	native/kernel/kernel.h native/kernel/tcalc_bridge.h native/kernel/batch.h native/open_memstream_v1.h \
	native/mam/cetta_mam_bucket10.h native/mam/cetta_mam_compact_index.h native/mam/cetta_mam_row_index.h native/mam/cetta_mam_spine_order.h native/mam/cetta_mam_slot_order.h native/mam/cetta_mam_decimal.h native/mam/cetta_mam_joint_choices.h \
	native/mam/cetta_qdag_plan.h native/mam/cetta_qdag_frame.h native/mam/cetta_qdag_bank.h
# The unit's sources: the calculus, the storage (persistent maps of atoms and
# the stores built on them) and the run by delta it includes, and the adapter
# of backend x86-flat.
TCALC_UNIT = native/tcalc/tcalc_core.c native/tcalc/tcalc_schedule.inc native/tcalc/tcalc_store.c native/tcalc/tcalc_trie.c native/tcalc/tcalc_plan.c \
	native/tcalc/tcalc_delta.c \
	native/tcalc/tcalc_flat.c native/tcalc/tcalc_kernel.c

ifeq ($(CESTA_BUILD),1)
# The export is a tracked generated artifact (tools/generated_artifact.sh): its identity names the core,
# the unit and its headers and the Cesta tool's own sources, so a fresh checkout uses the export as it is
# and a change of any of them exports (and checks) the core again.
CESTA_TOOL_INPUTS := $(addprefix $(CESTA_SOURCE)/,$(shell tools/cesta_tool.sh inputs "$(CESTA_SOURCE)"))
TCALC_CORE_INPUTS = native/tcalc/tcalc_core.cesta $(TCALC_UNIT) $(TCALC_HEADERS) $(CESTA_TOOL_INPUTS)
$(TCALC_CORE): $(TCALC_CORE_INPUTS) | $(CESTA)
	@set -eu; \
	if sh tools/generated_artifact.sh current $@.identity $@ -- $(TCALC_CORE_INPUTS); then exit 0; fi; \
	work=$$(mktemp "$@.XXXXXX"); trap 'rm -f "$$work"' EXIT INT TERM; \
	($(TCALC_OWNERSHIP) -o "$${work##*/}" $(TCALC_OWNERSHIP_FLAGS)); \
	sh tools/generated_artifact.sh publish "$$work" $@; \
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
TCALC_OSLF_SOURCE ?= $(abspath $(METTAPEDIA_LEAN_CHECKOUT)/artifacts/oslf-languages)
TCALC_CORPUS_DIR ?= $(TCALC_TEST_DIR)/gslt-corpus
TCALC_CORPUS_JOBS ?= 1
.PHONY: test-tcalc-gslt test-tcalc-gslt-strict
test-tcalc-gslt-strict: private TCALC_COMPLETENESS = --require-complete
test-tcalc-gslt-strict: TCALC_SCRIPT_STRICT = yes
test-tcalc-gslt test-tcalc-gslt-strict: $(BIN) test-tcalc-scripts
	python3 -B tests/tcalc/check_transform_corpus.py "$(abspath $(BIN))" "$(TCALC_GSLT_SOURCE)" "$(TCALC_CORPUS_DIR)" \
		--library "$(METTAPEDIA_LEAN_CHECKOUT)/artifacts/upstream-authoring-20261008" \
		--library "$(TCALC_OSLF_SOURCE)" --jobs "$(TCALC_CORPUS_JOBS)" $(TCALC_COMPLETENESS)

# Every script tests/tcalc/check_NAME.py is a test of its own, test-tcalc-script-NAME, and every
# tests/tcalc/modules/NAME/run.sh is test-tcalc-suite-NAME, so that make -j divides them. The names come from the
# directories: a new one runs without being named here, as `check_NAME.py CETTA WORK`, where it makes the directory
# WORK. Left out are
# - parts that other scripts import, with nothing to run;
TCALC_SCRIPT_PARTS = argument_partitions family_observers formation_alternatives judgment_collections path_lifting \
	reading_images schema_transport signature_transfers sort_formers
# - scripts that a target of their own runs, most of them with further programs;
TCALC_SCRIPT_TARGETED = compiler_coverage definition_corpus guest_transforms \
	allowances avoiding catalogues changed_pages commands commands_scaling computed_numbers computed_sorts declared_digits derivation_contexts family_rewriting \
	first_answers name_sorts nested_observatory opened_names plain_order planted_faults proof_recording question_sizes question_terms random_circles random_growth random_questions relation_scopes \
	scope_replay selected_outcomes session_answers session_commands session_sequents session_terms sessions sort_spellings sorts_of_steps unknown_rests
# - the corpus of modules and its inventory, which test-tcalc-gslt runs;
TCALC_SCRIPT_CORPUS = transform_corpus module_inventory
# - the replay in other proof checkers, which needs their programs and a pinned export: its first lines say how.
TCALC_SCRIPT_BY_HAND = lean_mmb
TCALC_SCRIPTS = $(filter-out $(TCALC_SCRIPT_PARTS) $(TCALC_SCRIPT_TARGETED) $(TCALC_SCRIPT_CORPUS) $(TCALC_SCRIPT_BY_HAND), \
	$(patsubst tests/tcalc/check_%.py,%,$(sort $(wildcard tests/tcalc/check_*.py))))
TCALC_SUITES = $(patsubst tests/tcalc/modules/%/run.sh,%,$(sort $(wildcard tests/tcalc/modules/*/run.sh)))
TCALC_SCRIPT_DIR ?= $(TCALC_TEST_DIR)/scripts
tcalc_scripts = $(addprefix test-tcalc-script-,$(1))
# With TCALC_SCRIPT_LANGUAGE=he the programs that were written for PeTTa run in HE (tests/tcalc/he_engine.py). The five
# transaction-bearing suites (choice_point, dispatch, logic, profile, resolve) run their pure checks in HE via the pure
# modules and keep their full pure + live transactional checks in PeTTa.
TCALC_SCRIPT_LANGUAGE ?= petta
TCALC_SCRIPT_ENGINE = $(abspath $(BIN))
TCALC_SCRIPT_IN_HE =
ifeq ($(TCALC_SCRIPT_LANGUAGE),he)
TCALC_SCRIPT_ENGINE = $(abspath tests/tcalc/he_engine.py)
test-tcalc-script-% test-tcalc-suite-%: export CETTA_ENGINE = $(abspath $(BIN))
test-tcalc-script-% test-tcalc-suite-%: export HE_CALLS = $(abspath $(TCALC_SCRIPT_DIR))/$@.calls
endif
# What ran in HE has added to the file of its calls.
TCALC_SCRIPT_ASKED = $(if $(filter he,$(TCALC_SCRIPT_LANGUAGE)),[ -s "$$HE_CALLS" ] || echo "SKIP $$script asks nothing in HE" >> "$$work.log";)
TCALC_SCRIPT_CHECK = \
	[ -s "$$work.log" ] || { echo "FAIL: $$script says nothing"; exit 1; }; \
	$(TCALC_SCRIPT_ASKED) \
	sed -n "s|^SKIP |SKIP $$script, |p" "$$work.log" >> "$$work.missing"; \
	cat "$$work.missing"; \
	echo "ran $$script: $$(tail -n 1 "$$work.log" | cut -c1-200)"

# What a script needs beside that: READS, files or directories that it is given before WORK; OPTIONS after WORK, and
# STRICT_OPTIONS after those in the strict run; ADDS, one option with a path which adds a part.
TCALC_SCRIPT_READS =
TCALC_SCRIPT_OPTIONS =
TCALC_SCRIPT_STRICT_OPTIONS =
TCALC_SCRIPT_ADDS =
TCALC_SCRIPT_STRICT =
TCALC_COMPILED_TESTS = builder_readings portable_bindings scoped_hypotheses indexed_focus inhabitants constructed_domains compatible_observations proved_steps transform_conversions transform_branches transform_allowances observed_commands
$(call tcalc_scripts,$(TCALC_COMPILED_TESTS)): TCALC_SCRIPT_READS = $(abspath $(TCALC_TEST_DIR))/tcalc_main
$(call tcalc_scripts,$(TCALC_COMPILED_TESTS)): $(TCALC_TEST_DIR)/tcalc_main
$(call tcalc_scripts,computed_premises): TCALC_SCRIPT_OPTIONS = --runner $(abspath $(TCALC_TEST_DIR))/tcalc_main
$(call tcalc_scripts,computed_premises): $(TCALC_TEST_DIR)/tcalc_main
$(call tcalc_scripts,inhabitants): TCALC_SCRIPT_ADDS = --examples $(TCALC_GSLT_SOURCE)/examples

# A census of authored selections, semantic comparisons of complete
# documents and focused probes exercise different properties.
TCALC_GUEST ?= petta
TCALC_DOCUMENTS ?= $(TCALC_GUEST)
TCALC_DOCUMENT_ROOT ?= .
TCALC_COVERAGE_SOURCE ?= $(abspath $(METTAPEDIA_LEAN_CHECKOUT)/../..)
.PHONY: test-tcalc-compiler-coverage test-tcalc-guest-transforms test-tcalc-definition-corpus
test-tcalc-compiler-coverage: $(BIN) $(TCALC_TEST_DIR)/tcalc_main
	python3 -B tests/tcalc/test_compiler_coverage.py
	@set -eu; run=$$(mktemp -d "$(TCALC_TEST_DIR)/coverage.XXXXXX"); \
	python3 -B tests/tcalc/check_compiler_coverage.py "$(abspath $(BIN))" "$(TCALC_TEST_DIR)/tcalc_main" \
		"$$run/work" "$$run/results" --mettapedia "$(TCALC_COVERAGE_SOURCE)" --jobs "$(TCALC_CORPUS_JOBS)"
test-tcalc-guest-transforms: $(BIN) $(TCALC_TEST_DIR)/tcalc_session_main
	python3 -B tests/tcalc/check_guest_transforms.py "$(abspath $(BIN))" "$(TCALC_TEST_DIR)/guest-$(TCALC_GUEST)" \
		"$(TCALC_GUEST)" --session-runner "$(TCALC_TEST_DIR)/tcalc_session_main"
test-tcalc-definition-corpus: $(BIN) $(TCALC_TEST_DIR)/tcalc_session_main
	python3 -B tests/tcalc/check_definition_corpus.py "$(abspath $(BIN))" "$(TCALC_TEST_DIR)/documents-$(TCALC_GUEST)" \
		"$(TCALC_DOCUMENTS)" "$(TCALC_DOCUMENT_ROOT)" --lang "$(TCALC_GUEST)" --jobs "$(TCALC_CORPUS_JOBS)" \
		--session-runner "$(TCALC_TEST_DIR)/tcalc_session_main"

$(call tcalc_scripts,behavior contextual_gslt core_collections declared_equations endpoint_sorts freshness_premises local_premises \
	modal premise_contexts premised_gslt quantified_premises relation_steps): TCALC_SCRIPT_READS = $(TCALC_OSLF_SOURCE)
$(call tcalc_scripts,imported_families indexed_folds judgment_notation sort_parameters): TCALC_SCRIPT_READS = $(TCALC_GSLT_SOURCE)
$(call tcalc_scripts,judgment_stages profile_replies): TCALC_SCRIPT_READS = $(TCALC_GSLT_SOURCE)/module
$(call tcalc_scripts,collection_replacement): TCALC_SCRIPT_READS = $(TCALC_GSLT_SOURCE)/module/CollectionIndependentMonoids.module
$(call tcalc_scripts,lean_gslt): TCALC_SCRIPT_READS = $(TCALC_GSLT_SOURCE)/module/LeanLogicFixtures.module
$(call tcalc_scripts,micromath_gslt micromath_history micromath_stock): TCALC_SCRIPT_READS = $(TCALC_GSLT_SOURCE)/module/MicromathKernel.module
$(call tcalc_scripts,opentheory_controls opentheory_gslt): TCALC_SCRIPT_READS = $(TCALC_GSLT_SOURCE)/module/OpenTheory.module
$(call tcalc_scripts,dependent_collections s7_stage_transport): TCALC_SCRIPT_READS = $(TCALC_GSLT_SOURCE)/examples/DependentCollections.module
$(call tcalc_scripts,typed_calls): TCALC_SCRIPT_READS = $(TCALC_GSLT_SOURCE)/module/LeanLogicFixtures.module
$(call tcalc_scripts,calculator family_laws he_definition layer_laws modal_transport_differential outside_oracles petta_definition): TCALC_SCRIPT_OPTIONS = --jobs 1
$(call tcalc_scripts,declared_equations freshness_premises): TCALC_SCRIPT_OPTIONS = --gslt-source $(TCALC_GSLT_SOURCE)
$(call tcalc_scripts,premised_gslt): TCALC_SCRIPT_OPTIONS = --metta-core $(TCALC_GSLT_SOURCE)/module/MeTTaCore.module
$(call tcalc_scripts,logical_framework): TCALC_SCRIPT_OPTIONS = --lean-root $(abspath $(METTAPEDIA_LEAN_CHECKOUT))
$(call tcalc_scripts,micromath_history micromath_stock): TCALC_SCRIPT_OPTIONS = --client $(abspath $(TCALC_TEST_DIR))/tcalc_set_history
$(call tcalc_scripts,micromath_history micromath_stock): $(TCALC_TEST_DIR)/tcalc_set_history
$(call tcalc_scripts,indexed_formation judgment_computation modal_transport_differential theory_maps): TCALC_SCRIPT_ADDS = --gslt-source $(TCALC_GSLT_SOURCE)
$(call tcalc_scripts,judgments_with_proofs): TCALC_SCRIPT_ADDS = --modules $(TCALC_GSLT_SOURCE)/module
$(call tcalc_scripts,outside_oracles): TCALC_SCRIPT_ADDS = --artifacts-dir $(abspath $(METTAPEDIA_LEAN_CHECKOUT))/artifacts
$(call tcalc_scripts,two_visits): TCALC_SCRIPT_OPTIONS = $(if $(filter 1,$(ENABLE_PRIME_CAUSAL_RECEIPTS)),,--without-history)
$(call tcalc_scripts,firing_support ordered_schedules scheduled_joins): TCALC_SCRIPT_ADDS = \
	--lean-source $(abspath $(METTAPEDIA_LEAN_CHECKOUT))/Mettapedia/GSLT/Compilation/Correctness
$(call tcalc_scripts,lean_gslt micromath_stock opentheory_controls opentheory_gslt sort_parameters): TCALC_SCRIPT_STRICT_OPTIONS = --require-complete
$(call tcalc_scripts,collection_replacement modal_transport_differential): TCALC_SCRIPT_STRICT_OPTIONS = --full
$(call tcalc_scripts,family_laws layer_laws): TCALC_SCRIPT_STRICT_OPTIONS = --strict-xfail
$(call tcalc_scripts,outside_oracles): TCALC_SCRIPT_STRICT_OPTIONS = --mutations --full
$(call tcalc_scripts,s7_stage_transport): TCALC_SCRIPT_STRICT_OPTIONS = --lean-root $(abspath $(METTAPEDIA_LEAN_CHECKOUT))

# Track missing inputs, explicit skips and empty host runs. A partial
# run cannot produce the complete verdict. In strict mode it also fails.
.PHONY: test-tcalc-scripts $(call tcalc_scripts,$(TCALC_SCRIPTS)) $(addprefix test-tcalc-suite-,$(TCALC_SUITES))
SUITE_CORRECTNESS_GATES += test-tcalc-scripts
$(call tcalc_scripts,$(TCALC_SCRIPTS)): test-tcalc-script-%: $(BIN)
	@set -eu; script=tests/tcalc/check_$*.py; work=$(TCALC_SCRIPT_DIR)/$*; mkdir -p $(TCALC_SCRIPT_DIR); \
	rm -rf "$$work" "$$work.missing"; \
	for path in $(filter /%,$(TCALC_SCRIPT_READS) $(TCALC_SCRIPT_OPTIONS)); do \
		[ -e "$$path" ] || { echo "SKIP $$script needs $$path" | tee "$$work.missing"; exit 0; }; \
	done; \
	set -- $(TCALC_SCRIPT_ADDS); \
	if [ $$# -eq 2 ] && [ ! -e "$$2" ]; then \
		echo "SKIP part of $$script needs $$2" > "$$work.missing"; set --; fi; \
	$(if $(filter he,$(TCALC_SCRIPT_LANGUAGE)),: > "$$HE_CALLS";) \
	python3 -B "$$script" "$(TCALC_SCRIPT_ENGINE)" $(TCALC_SCRIPT_READS) "$$work" $(TCALC_SCRIPT_OPTIONS) $(TCALC_SCRIPT_IN_HE) "$$@" \
		$(if $(TCALC_SCRIPT_STRICT),$(TCALC_SCRIPT_STRICT_OPTIONS)) > "$$work.log" 2>&1 || \
		{ tail -n 40 "$$work.log"; echo "FAIL: $$script ($$work.log)"; exit 1; }; \
	$(TCALC_SCRIPT_CHECK)
$(addprefix test-tcalc-suite-,$(TCALC_SUITES)): test-tcalc-suite-%: $(BIN)
	@set -eu; script=tests/tcalc/modules/$*/run.sh; work=$(abspath $(TCALC_SCRIPT_DIR))/suite-$*; mkdir -p $(TCALC_SCRIPT_DIR); \
	rm -rf "$$work" "$$work.missing"; \
	$(if $(filter he,$(TCALC_SCRIPT_LANGUAGE)),: > "$$HE_CALLS";) \
	sh "$$script" "$(TCALC_SCRIPT_ENGINE)" "$$work" > "$$work.log" 2>&1 || \
		{ tail -n 40 "$$work.log"; echo "FAIL: $$script ($$work.log)"; exit 1; }; \
	$(TCALC_SCRIPT_CHECK)
# Random programs whose judgments ask each other in circles. With one expected fact changed the script has to fail.
.PHONY: test-tcalc-random-circles
test-tcalc-random-circles: $(BIN)
	@python3 -B tests/tcalc/check_random_circles.py "$(abspath $(BIN))" 1 500
	@said="$$(python3 -B tests/tcalc/check_random_circles.py "$(abspath $(BIN))" 1 500 --lie 2>&1)" && status=0 || status=$$?; \
	case "$$status $$said" in "1 EXPECTED FAIL"*) ;; \
		*) echo "FAIL: tests/tcalc/check_random_circles.py does not notice a changed fact"; exit 1 ;; esac
# Random theories and an extension of each: where the extension is accepted, every state of the old theory has the same
# successors in both.
.PHONY: test-tcalc-random-growth
SUITE_CORRECTNESS_GATES += test-tcalc-random-growth
test-tcalc-random-growth: $(BIN) tests/tcalc/check_random_growth.py
	@set -eu; work=$(abspath $(TCALC_TEST_DIR))/random-growth; mkdir -p "$$work"; \
	$(CETTA_SCRIPT_RUN_ENV) python3 -B tests/tcalc/check_random_growth.py "$(abspath $(BIN))" petta 1 8 2 "$$work" > "$$work/summary"; cat "$$work/summary"; \
	if grep -qE '^DIFFERENT |^[0-9]+ silent$$' "$$work/summary"; then \
		echo 'FAIL: an accepted extension changes the successors of an old state, or a theory has no verdict'; exit 1; \
	fi; \
	grep -qE '^[1-9][0-9]* accepted$$' "$$work/summary"; \
	grep -qE '^[1-9][0-9]* points asked$$' "$$work/summary"

# The declarations of a family rewritten in ways that cannot change an answer: other names, another order, aliases, a
# definition written out or taken out.
TCALC_FAMILY_REWRITING_FILES = examples/LinkedVisits.module examples/PermissionRows.module tests/tcalc/sparse_offers.module
.PHONY: test-tcalc-family-rewriting
SUITE_CORRECTNESS_GATES += test-tcalc-family-rewriting
test-tcalc-family-rewriting: $(BIN) tests/tcalc/check_family_rewriting.py $(TCALC_FAMILY_REWRITING_FILES)
	@set -eu; work=$(abspath $(TCALC_TEST_DIR))/family-rewriting; mkdir -p "$$work"; \
	$(CETTA_SCRIPT_RUN_ENV) KINDS="all shadow" UNIT=4000 HIGH=2 python3 -B tests/tcalc/check_family_rewriting.py \
		"$(abspath $(BIN))" "$$work" 1 2 $(TCALC_FAMILY_REWRITING_FILES) > "$$work/summary"; cat "$$work/summary"; \
	grep -qE '^answers compared [1-9][0-9]* different 0$$' "$$work/summary"; \
	if grep -qF "'no answer'" "$$work/summary"; then \
		echo 'FAIL: a question of the original file has no answer'; exit 1; \
	fi

test-tcalc-scripts: $(call tcalc_scripts,$(TCALC_SCRIPTS)) $(addprefix test-tcalc-suite-,$(TCALC_SUITES)) test-tcalc-random-circles \
		test-tcalc-random-growth test-tcalc-family-rewriting
	@set -eu; missing="$$(cat $(TCALC_SCRIPTS:%=$(TCALC_SCRIPT_DIR)/%.missing) $(TCALC_SUITES:%=$(TCALC_SCRIPT_DIR)/suite-%.missing))"; \
	if [ -n "$$missing" ]; then \
		printf '%s\n' "$$missing"; echo "INCOMPLETE: some Transform checks did not run"; \
		test -z "$(TCALC_SCRIPT_STRICT)"; \
	else \
		echo "PASS: $(words $(TCALC_SCRIPTS) $(TCALC_SUITES)) Transform scripts and suites"; \
	fi
TCALC_TEST_CFLAGS ?= -O2 -g -std=c11 -pthread -Wall -Wextra -Wpedantic -Werror -Wshadow \
	-Wconversion -Wno-sign-conversion -D_POSIX_C_SOURCE=200809L
TCALC_SANITIZE_CFLAGS ?= -O1 -g -std=c11 -pthread -Wall -Wextra -Werror -D_POSIX_C_SOURCE=200809L \
	-fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer
TCALC_TEST_INCLUDES = -Inative/tcalc -I$(TCALC_REF_DIR)
TCALC_FIXTURES = $(sort $(wildcard tests/tcalc/*.tcalc tests/tcalc/*.rho tests/tcalc/*.chr))

$(TCALC_TEST_DIR):
	mkdir -p $@

# The sources of the calculus are compiled once for all test programs with the same settings: as they are, with
# sanitizers, and with sanitizers and tables that move (test-tcalc-moving-tables). The inference service and the solver
# are among them, so these settings reach them as well. (The solver's inner loops use its short names again.)
TCALC_FLAGS_plain = $(TCALC_TEST_CFLAGS)
TCALC_FLAGS_sanitized = $(TCALC_SANITIZE_CFLAGS)
TCALC_FLAGS_moving-tables = $(TCALC_SANITIZE_CFLAGS) -DTC_MOVE_TABLES=1024
TCALC_SERVICE_SRC = $(addprefix native/tcalc/,tcalc_inference.c tcalc_solver.c tcalc_premises.c) src/deep_call.c
tcalc_objects = $(patsubst %.c,$(TCALC_TEST_DIR)/$(1)/%.o,$(2) $(TCALC_SERVICE_SRC))
define tcalc_object_rule
$(TCALC_TEST_DIR)/$(1)/native/tcalc/tcalc_syntax.o: $(TCALC_READER_HEADERS)
$(call tcalc_objects,$(1),$(TCALC_SRC) $(CHECKED_SRC)): $(TCALC_TEST_DIR)/$(1)/%.o: %.c native/tcalc/build.mk
	@mkdir -p $$(@D)
	$$(CC) $$(TCALC_FLAGS_$(1)) $$(if $$(filter %/tcalc_solver.c,$$<),-Wno-shadow) $$(TCALC_TEST_INCLUDES) -MMD -MP -c $$< -o $$@
-include $(patsubst %.o,%.d,$(call tcalc_objects,$(1),$(TCALC_SRC) $(CHECKED_SRC)))
endef
$(foreach kind,plain sanitized moving-tables,$(eval $(call tcalc_object_rule,$(kind))))
# The whole calculus with its command line, and the core with the reader.
tcalc_whole = $(call tcalc_objects,$(1),$(TCALC_SRC) $(CHECKED_SRC)) $(TCALC_X86_LINK) $(TCALC_SOLVER_IMAGES)
tcalc_small = $(call tcalc_objects,$(1),$(TCALC_CORE_SRC) native/tcalc/tcalc_syntax.c) $(TCALC_SOLVER_IMAGES)
# A test program is its own source and these objects. A changed header makes it again.
tcalc_test_program = $(CC) $(TCALC_FLAGS_$(1)) $(TCALC_TEST_INCLUDES) $(filter %.c %.o,$^) $(2) -o $@

# The core, the reader and the runner on their own, without the rest of CeTTa.
# The command line reads the entry tcalc.shortcuts of checked execution (src/checked.h).
# tcalc_session_main is the same core answering one operation after the other.
$(addprefix $(TCALC_TEST_DIR)/,tcalc_main tcalc_session_main): $(TCALC_TEST_DIR)/%: \
		tests/tcalc/%.c $(call tcalc_whole,plain) $(TCALC_HEADERS) | $(TCALC_TEST_DIR)
	$(call tcalc_test_program,plain)
$(addprefix $(TCALC_TEST_DIR)/,tcalc_main_sanitized tcalc_session_main_sanitized): $(TCALC_TEST_DIR)/%_sanitized: \
		tests/tcalc/%.c $(call tcalc_whole,sanitized) $(TCALC_HEADERS) | $(TCALC_TEST_DIR)
	$(call tcalc_test_program,sanitized)

$(TCALC_TEST_DIR)/tcalc_frontier_test: tests/tcalc/tcalc_frontier_test.c \
		$(call tcalc_whole,sanitized) $(TCALC_HEADERS) | $(TCALC_TEST_DIR)
	$(call tcalc_test_program,sanitized,-pthread)

.PHONY: test-tcalc-proof-frontier
test-tcalc-core: test-tcalc-proof-frontier
test-tcalc-proof-frontier: $(TCALC_TEST_DIR)/tcalc_frontier_test
	@$<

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
$(addprefix $(TCALC_TEST_DIR)/,tcalc_successors_test tcalc_decide_test): $(TCALC_TEST_DIR)/%: \
		tests/tcalc/%.c $(call tcalc_small,sanitized) $(TCALC_HEADERS) | $(TCALC_TEST_DIR)
	$(call tcalc_test_program,sanitized)

TCALC_PLAIN_TESTS = tcalc_context_test tcalc_binder_test tcalc_spelling_rows_test tcalc_field_clash_test tcalc_formed_terms_test tcalc_sort_form_test \
	tcalc_numbers_test tcalc_names_test tcalc_digits_test tcalc_dropped_terms_test tcalc_inference_index_test \
	tcalc_closed_test tcalc_frame_values_test tcalc_command_store_test tcalc_search_test tcalc_conclusions_test tcalc_qdag_test \
	tcalc_set_history
$(addprefix $(TCALC_TEST_DIR)/,$(TCALC_PLAIN_TESTS) tcalc_random_questions): $(TCALC_TEST_DIR)/%: \
		tests/tcalc/%.c $(call tcalc_small,plain) $(TCALC_HEADERS) | $(TCALC_TEST_DIR)
	$(call tcalc_test_program,plain)

TCALC_PARALLEL_HEADERS = native/tcalc/tcalc_parallel.h native/mam/cetta_mam_parallel_prefix.h native/mam/cetta_mam_prefix_wave.h

# Closed Transform values cross a Q-DAG stream before replay by the generated checker.
.PHONY: test-tcalc-qdag
test-tcalc: test-tcalc-qdag
test-tcalc-qdag: $(BIN) $(TCALC_TEST_DIR)/tcalc_qdag_test tests/tcalc/check_proof_recording.py tests/tcalc/check_selected_outcomes.py
	@$(TCALC_TEST_DIR)/tcalc_qdag_test
	$(CETTA_SCRIPT_RUN_ENV) python3 -B tests/tcalc/check_selected_outcomes.py "$(abspath $(BIN))"
	$(CETTA_SCRIPT_RUN_ENV) python3 -B tests/tcalc/check_proof_recording.py "$(abspath $(BIN))" \
		--qdag "$(abspath $(TCALC_TEST_DIR)/tcalc_qdag_test)"

# Shared parallel-prefix wave engine and Transform parallel batch client.
$(TCALC_TEST_DIR)/tcalc_prefix_wave_test: tests/tcalc/tcalc_prefix_wave_test.c \
		$(call tcalc_whole,plain) $(TCALC_HEADERS) $(TCALC_PARALLEL_HEADERS) | $(TCALC_TEST_DIR)
	$(call tcalc_test_program,plain,-pthread)

$(TCALC_TEST_DIR)/tcalc_prefix_wave_faults: tests/tcalc/tcalc_prefix_wave_faults.c tests/tcalc/refused_requests.h \
		$(call tcalc_whole,plain) $(TCALC_HEADERS) $(TCALC_PARALLEL_HEADERS) | $(TCALC_TEST_DIR)
	$(call tcalc_test_program,plain,-pthread $(TCALC_REFUSED_REQUESTS) -Xlinker --wrap=pthread_create -Xlinker --wrap=pthread_attr_setstacksize \
        -Xlinker --wrap=tc_judgments_open_queries -Xlinker --wrap=tc_judgment_session_run_query)

# The arithmetic of numbers needs nothing else.
$(TCALC_TEST_DIR)/tcalc_natural_test: tests/tcalc/tcalc_natural_test.c native/tcalc/tcalc_natural.c native/tcalc/tcalc_natural.h | $(TCALC_TEST_DIR)
	$(CC) $(TCALC_SANITIZE_CFLAGS) $(TCALC_TEST_INCLUDES) $< native/tcalc/tcalc_natural.c -o $@

# Nor do the texts that are written into memory.
$(TCALC_TEST_DIR)/tcalc_text_test: tests/tcalc/tcalc_text_test.c tests/tcalc/refused_requests.h native/tcalc/tcalc_memory.c native/tcalc/tcalc_memory.h native/open_memstream_v1.h | $(TCALC_TEST_DIR)
	$(CC) $(TCALC_TEST_CFLAGS) $(TCALC_TEST_INCLUDES) $< native/tcalc/tcalc_memory.c -o $@

# The same test where even a small scheme is translated as one with equal parts.
$(TCALC_TEST_DIR)/tcalc_closed_parts_test: tests/tcalc/tcalc_closed_test.c native/tcalc/tcalc_closed.c \
		$(filter-out %/tcalc_closed.o,$(call tcalc_small,plain)) $(TCALC_HEADERS) | $(TCALC_TEST_DIR)
	$(call tcalc_test_program,plain,-DTC_CLOSED_MOST_PARTS=2 -DTC_CLOSED_FEW_PARTS=0)

$(TCALC_TEST_DIR)/tcalc_compiled_test: tests/tcalc/tcalc_compiled_test.c \
		$(call tcalc_objects,sanitized,$(TCALC_CORE_SRC) native/tcalc/tcalc_compiled.c native/tcalc/tcalc_binary.c) \
		$(TCALC_SOLVER_IMAGES) $(TCALC_HEADERS) | $(TCALC_TEST_DIR)
	$(call tcalc_test_program,sanitized)

TCALC_REFUSED_REQUESTS = -Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc
$(TCALC_TEST_DIR)/tcalc_allocation_faults: tests/tcalc/tcalc_allocation_faults.c tests/tcalc/refused_requests.h \
		$(call tcalc_small,sanitized) $(TCALC_HEADERS) | $(TCALC_TEST_DIR)
	$(call tcalc_test_program,sanitized,$(TCALC_REFUSED_REQUESTS))

# The same for the questions of pages. Each refused request has a process of its own, so without sanitizers, and the
# two pages whose questions take longest are left out.
$(TCALC_TEST_DIR)/tcalc_answer_faults: tests/tcalc/tcalc_allocation_faults.c tests/tcalc/refused_requests.h \
		$(call tcalc_small,plain) $(TCALC_HEADERS) | $(TCALC_TEST_DIR)
	$(call tcalc_test_program,plain,$(TCALC_REFUSED_REQUESTS))
TCALC_QUESTION_PAGES = $(filter %.tcalc,$(TCALC_FIXTURES)) $(filter-out %/collection_proposals.tcalc %/assumptions.tcalc,\
	$(sort $(wildcard tests/tcalc/higher_order/*.tcalc)))

# And for the operations of a session, which drops the terms that it does not need before each of them, and while a
# question is open.
$(TCALC_TEST_DIR)/tcalc_session_faults: tests/tcalc/tcalc_session_faults.c tests/tcalc/refused_requests.h \
		$(call tcalc_whole,plain) $(TCALC_HEADERS) | $(TCALC_TEST_DIR)
	$(call tcalc_test_program,plain,$(TCALC_REFUSED_REQUESTS))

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

test-tcalc-core: $(TCALC_TEST_DIR)/tcalc_main_sanitized $(TCALC_TEST_DIR)/tcalc_session_main_sanitized $(TCALC_TEST_DIR)/tcalc_successors_test $(TCALC_TEST_DIR)/tcalc_decide_test $(TCALC_TEST_DIR)/tcalc_allocation_faults \
		$(TCALC_TEST_DIR)/tcalc_answer_faults $(TCALC_TEST_DIR)/tcalc_session_faults \
		$(TCALC_TEST_DIR)/tcalc_compiled_test $(TCALC_TEST_DIR)/tcalc_context_test $(TCALC_TEST_DIR)/tcalc_binder_test $(TCALC_TEST_DIR)/tcalc_spelling_rows_test $(TCALC_TEST_DIR)/tcalc_field_clash_test \
		$(TCALC_TEST_DIR)/tcalc_formed_terms_test $(TCALC_TEST_DIR)/tcalc_sort_form_test $(TCALC_TEST_DIR)/tcalc_numbers_test $(TCALC_TEST_DIR)/tcalc_names_test $(TCALC_TEST_DIR)/tcalc_digits_test $(TCALC_TEST_DIR)/tcalc_dropped_terms_test $(TCALC_TEST_DIR)/tcalc_natural_test $(TCALC_TEST_DIR)/tcalc_text_test $(TCALC_TEST_DIR)/tcalc_inference_index_test \
		$(TCALC_TEST_DIR)/tcalc_closed_test $(TCALC_TEST_DIR)/tcalc_closed_parts_test $(TCALC_TEST_DIR)/tcalc_frame_values_test $(TCALC_TEST_DIR)/tcalc_command_store_test $(TCALC_TEST_DIR)/tcalc_search_test $(TCALC_TEST_DIR)/tcalc_conclusions_test $(TCALC_TEST_DIR)/tcalc_growth_test $(TCALC_TEST_DIR)/tcalc_prefix_wave_test $(TCALC_TEST_DIR)/tcalc_prefix_wave_faults
	$(call tcalc_check,$(TCALC_TEST_DIR)/tcalc_main_sanitized,standalone core with sanitizers)
	$(call tcalc_plans_check,$(TCALC_TEST_DIR)/tcalc_main_sanitized)
	python3 -B tests/tcalc/check_declared_digits.py $(TCALC_TEST_DIR)/tcalc_main_sanitized
	python3 -B tests/tcalc/check_computed_numbers.py $(TCALC_TEST_DIR)/tcalc_main_sanitized --values
	python3 -B tests/tcalc/check_sessions.py $(TCALC_TEST_DIR)/tcalc_session_main_sanitized --seeds 8
	python3 -B tests/tcalc/check_session_sequents.py $(TCALC_TEST_DIR)/tcalc_session_main_sanitized
	python3 -B tests/tcalc/check_session_answers.py $(TCALC_TEST_DIR)/tcalc_session_main_sanitized
	python3 -B tests/tcalc/check_session_commands.py $(TCALC_TEST_DIR)/tcalc_main_sanitized $(TCALC_TEST_DIR)/tcalc_session_main_sanitized
	@$(TCALC_TEST_DIR)/tcalc_successors_test
	@$(TCALC_TEST_DIR)/tcalc_decide_test
	@$(TCALC_TEST_DIR)/tcalc_context_test
	@$(TCALC_TEST_DIR)/tcalc_binder_test
	@$(TCALC_TEST_DIR)/tcalc_spelling_rows_test
	@$(TCALC_TEST_DIR)/tcalc_field_clash_test
	@$(TCALC_TEST_DIR)/tcalc_formed_terms_test
	@$(TCALC_TEST_DIR)/tcalc_sort_form_test
	@$(TCALC_TEST_DIR)/tcalc_numbers_test
	@$(TCALC_TEST_DIR)/tcalc_names_test
	@$(TCALC_TEST_DIR)/tcalc_digits_test
	@$(TCALC_TEST_DIR)/tcalc_dropped_terms_test
	@$(TCALC_TEST_DIR)/tcalc_natural_test
	@$(TCALC_TEST_DIR)/tcalc_text_test
	@$(TCALC_TEST_DIR)/tcalc_inference_index_test
	@$(TCALC_TEST_DIR)/tcalc_closed_test
	@$(TCALC_TEST_DIR)/tcalc_closed_parts_test
	@$(TCALC_TEST_DIR)/tcalc_frame_values_test
	@$(TCALC_TEST_DIR)/tcalc_command_store_test
	@$(TCALC_TEST_DIR)/tcalc_search_test
	@$(TCALC_TEST_DIR)/tcalc_conclusions_test
	@$(TCALC_TEST_DIR)/tcalc_compiled_test
	@$(TCALC_TEST_DIR)/tcalc_allocation_faults
	@$(TCALC_TEST_DIR)/tcalc_answer_faults $(TCALC_QUESTION_PAGES)
	@$(TCALC_TEST_DIR)/tcalc_session_faults
	@$(TCALC_TEST_DIR)/tcalc_growth_test
	@$(TCALC_TEST_DIR)/tcalc_growth_test step-one
	@$(TCALC_TEST_DIR)/tcalc_prefix_wave_test
	@$(TCALC_TEST_DIR)/tcalc_prefix_wave_faults

# Addresses held too long: every new term gives the tables of the pool another
# place and spoils the old one (TC_MOVE_TABLES, tcalc_records.h), so with the
# address sanitizer each use of a held address is reported.  The sessions drop
# the terms that they do not need any more before each operation there, and not
# only when they have very many (CETTA_TCALC_SESSION_ROOM, tcalc_cli.c): a term
# that is still needed is gone then, and another one has its number.  The same
# setting for the whole of cetta, whose proof engines keep further tables that
# way, is TCALC_MOVING_TABLES=1024 on the make command line, best together with
# ENABLE_SANITIZERS=1.
TCALC_MOVING_DIR = $(TCALC_TEST_DIR)/moving-tables
TCALC_MOVING_TESTS = $(addprefix $(TCALC_MOVING_DIR)/,moving_tables scoped_capture tcalc_compiled_test \
	tcalc_successors_test tcalc_decide_test tcalc_prefix_wave_test $(filter-out tcalc_set_history,$(TCALC_PLAIN_TESTS)))
TCALC_MOVING_RUNNERS = $(addprefix $(TCALC_MOVING_DIR)/,tcalc_main tcalc_session_main)
$(TCALC_MOVING_TESTS) $(TCALC_MOVING_RUNNERS): $(TCALC_MOVING_DIR)/%: tests/tcalc/%.c $(call tcalc_whole,moving-tables) $(TCALC_HEADERS) $(TCALC_PARALLEL_HEADERS)
	@mkdir -p $(@D)
	$(call tcalc_test_program,moving-tables)

.PHONY: test-tcalc-moving-tables
SUITE_CORRECTNESS_GATES += test-tcalc-moving-tables
test-tcalc-moving-tables: $(TCALC_MOVING_TESTS) $(TCALC_MOVING_RUNNERS)
	@set -e; for t in $(TCALC_MOVING_TESTS); do $$t; done
	$(call tcalc_check,$(TCALC_MOVING_DIR)/tcalc_main,standalone core with moving tables)
	python3 -B tests/tcalc/check_reflection.py $(TCALC_MOVING_DIR)/tcalc_main $(TCALC_MOVING_DIR)/reflection --standalone
	python3 -B tests/tcalc/check_session_terms.py $(TCALC_MOVING_DIR)/tcalc_session_main
	python3 -B tests/tcalc/check_question_terms.py $(TCALC_MOVING_DIR)/tcalc_session_main --numbers
	CETTA_TCALC_SESSION_ROOM=0 python3 -B tests/tcalc/check_session_sequents.py $(TCALC_MOVING_DIR)/tcalc_session_main
	python3 -B tests/tcalc/check_session_answers.py $(TCALC_MOVING_DIR)/tcalc_session_main
	CETTA_TCALC_SESSION_ROOM=0 python3 -B tests/tcalc/check_sessions.py $(TCALC_MOVING_DIR)/tcalc_session_main --seeds 8

# The comparison of the shortcuts with the full computation fails when it must:
# a runner whose first successor looked up is another state
# (CETTA_MUTATION_TCALC_DERIVED_SUCCESSOR) reports the disagreement, checked and
# sampled; the runner as built counts comparisons of every kind, all agreeing
# (tests/tcalc/shortcuts_comparison.sh).
TCALC_SHORTCUTS_MUTANT = $(TCALC_TEST_DIR)/tcalc_main_derived_successor_mutant
$(TCALC_SHORTCUTS_MUTANT): tests/tcalc/tcalc_main.c $(TCALC_CORE) \
		$(filter-out %/tcalc_core.export.o,$(call tcalc_whole,plain)) $(TCALC_HEADERS) | $(TCALC_TEST_DIR)
	$(call tcalc_test_program,plain,-DCETTA_MUTATION_TCALC_DERIVED_SUCCESSOR)

.PHONY: test-tcalc-shortcuts-comparison
SUITE_CORRECTNESS_GATES += test-tcalc-shortcuts-comparison
test-tcalc-shortcuts-comparison: $(TCALC_TEST_DIR)/tcalc_main $(TCALC_SHORTCUTS_MUTANT)
	@sh tests/tcalc/shortcuts_comparison.sh $(TCALC_TEST_DIR)/tcalc_main $(TCALC_SHORTCUTS_MUTANT) $(TCALC_FIXTURES)

# How a question is answered: which inferences are tried, what the question
# depends on, what stays in doubt, first answers, absences, and the sorts of
# names. Each planted fault in these has to fail one of the fixtures that
# test-tcalc-core runs.
.PHONY: test-tcalc-planted-faults
SUITE_COMPREHENSIVE_GATES += test-tcalc-planted-faults
test-tcalc-planted-faults: $(TCALC_TEST_DIR)/tcalc_main $(TCALC_SOLVER) $(TCALC_DEEP_CALL)
	python3 -B tests/tcalc/check_planted_faults.py $(TCALC_TEST_DIR)/planted-faults $(CC) $(TCALC_TEST_CFLAGS) $(TCALC_TEST_INCLUDES) \
		tests/tcalc/tcalc_main.c $(TCALC_SRC) native/tcalc/tcalc_inference.c $(CHECKED_SRC) $(TCALC_X86_LINK) $(TCALC_SOLVER) $(TCALC_DEEP_CALL)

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
$(TCALC_TEST_DIR)/tcalc_growth_test: tests/tcalc/tcalc_growth_test.c $(call tcalc_small,plain) $(TCALC_HEADERS) | $(TCALC_TEST_DIR)
	$(call tcalc_test_program,plain)

.PHONY: test-tcalc-growth test-tcalc-growth-step-one
test-tcalc-growth: $(TCALC_TEST_DIR)/tcalc_growth_test
	@$(TCALC_TEST_DIR)/tcalc_growth_test
test-tcalc-growth-step-one: $(TCALC_TEST_DIR)/tcalc_growth_test
	@$(TCALC_TEST_DIR)/tcalc_growth_test step-one

# Random theories (tests/tcalc/random_theories.py): what a long session answers,
# with the numbers of its terms given out again and declarations added half way,
# is what is answered alone.
.PHONY: test-tcalc-random-questions
SUITE_CORRECTNESS_GATES += test-tcalc-random-questions
test-tcalc-random-questions: $(TCALC_TEST_DIR)/tcalc_random_questions tests/tcalc/check_random_questions.py tests/tcalc/random_theories.py
	python3 -B tests/tcalc/check_random_questions.py $< 1 60 $(TCALC_TEST_DIR)/random-questions
	python3 -B tests/tcalc/check_random_questions.py $< 1 60 $(TCALC_TEST_DIR)/random-questions --values

TCALC_CETTA = tests/tcalc/run_cetta.sh $(abspath $(BIN))
# Commands on a CeTTa space (tcalc_space.c) that refuses a change, and where the machine refuses memory.
TCALC_SPACE_COMMANDS_TEST = $(TCALC_TEST_DIR)/tcalc_space_commands_test
$(TCALC_SPACE_COMMANDS_TEST): tests/tcalc/tcalc_space_commands_test.c tests/tcalc/refused_requests.h $(BIN) | $(TCALC_TEST_DIR)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. $< $(FALLBACK_EVAL_TEST_LINK_OBJ) \
		-Wl,--wrap=space_add_atom_ids_batch,--wrap=space_remove_atom_id -Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc \
		$(LDFLAGS) -o $@

# What passes between MeTTa and the calculus as a long text, where a request for a longer one is refused.
TCALC_LONG_TEXTS_TEST = $(TCALC_TEST_DIR)/tcalc_long_texts_test
$(TCALC_LONG_TEXTS_TEST): tests/tcalc/tcalc_long_texts_test.c tests/tcalc/refused_requests.h $(BIN) | $(TCALC_TEST_DIR)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. $< $(FALLBACK_EVAL_TEST_LINK_OBJ) \
		-Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc $(LDFLAGS) -o $@

test-tcalc: $(BIN) $(TCALC_SPACE_COMMANDS_TEST) $(TCALC_LONG_TEXTS_TEST) $(TCALC_TEST_DIR)/tcalc_main $(TCALC_TEST_DIR)/tcalc_session_main
	$(call tcalc_check,$(TCALC_CETTA),cetta --lang tcalc)
	@$(TCALC_SPACE_COMMANDS_TEST)
	@$(TCALC_LONG_TEXTS_TEST)
	python3 -B tests/tcalc/check_commands.py "$(abspath $(BIN))" $(TCALC_TEST_DIR)/tcalc_main
	python3 -B tests/tcalc/check_commands_scaling.py "$(abspath $(BIN))" $(TCALC_TEST_DIR)/tcalc_session_main
	python3 -B tests/tcalc/check_sessions.py $(TCALC_TEST_DIR)/tcalc_session_main --cetta "$(abspath $(BIN))"
	python3 -B tests/tcalc/check_session_sequents.py $(TCALC_TEST_DIR)/tcalc_session_main
	python3 -B tests/tcalc/check_session_answers.py $(TCALC_TEST_DIR)/tcalc_session_main
	python3 -B tests/tcalc/check_question_sizes.py $(TCALC_TEST_DIR)/tcalc_session_main
	python3 -B tests/tcalc/check_plain_order.py $(TCALC_TEST_DIR)/tcalc_session_main
	python3 -B tests/tcalc/check_session_commands.py $(TCALC_TEST_DIR)/tcalc_main $(TCALC_TEST_DIR)/tcalc_session_main
	python3 -B tests/tcalc/check_session_terms.py $(TCALC_TEST_DIR)/tcalc_session_main --memory
	python3 -B tests/tcalc/check_question_terms.py $(TCALC_TEST_DIR)/tcalc_session_main
	python3 -B tests/tcalc/check_relation_scopes.py "$(abspath $(BIN))"
	python3 -B tests/tcalc/check_sort_spellings.py "$(abspath $(BIN))"
	python3 -B tests/tcalc/check_derivation_contexts.py "$(abspath $(BIN))"
	python3 -B tests/tcalc/check_name_sorts.py "$(abspath $(BIN))"
	python3 -B tests/tcalc/check_opened_names.py "$(abspath $(BIN))"
	python3 -B tests/tcalc/check_first_answers.py "$(abspath $(BIN))"
	python3 -B tests/tcalc/check_avoiding.py "$(abspath $(BIN))"
	python3 -B tests/tcalc/check_allowances.py "$(abspath $(BIN))"
	python3 -B tests/tcalc/check_sorts_of_steps.py "$(abspath $(BIN))" --session $(TCALC_TEST_DIR)/tcalc_session_main
	python3 -B tests/tcalc/check_changed_pages.py "$(abspath $(BIN))"
	python3 -B tests/tcalc/check_computed_sorts.py "$(abspath $(BIN))"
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

# The tests of answers again with a session in place of cetta: there nobody reads the steps on which the answers rest.
.PHONY: test-tcalc-answers-alone
test-tcalc: test-tcalc-answers-alone
test-tcalc-answers-alone: export TCALC_SESSION = $(TCALC_TEST_DIR)/tcalc_session_main
test-tcalc-answers-alone: export TCALC_CETTA = $(abspath $(BIN))
test-tcalc-answers-alone: $(BIN) $(TCALC_TEST_DIR)/tcalc_session_main
	python3 -B tests/tcalc/check_first_answers.py tests/tcalc/ask_in_session.py
	python3 -B tests/tcalc/check_allowances.py tests/tcalc/ask_in_session.py
	python3 -B tests/tcalc/check_random_circles.py tests/tcalc/ask_in_session.py 1 200
	python3 -B tests/tcalc/check_sorts_of_steps.py tests/tcalc/ask_in_session.py 1 100

# The fixtures again under --space-engine native (tcalc_space.c): each prints
# exactly its .expected, explored-state counts included, its atoms in a native
# CeTTa space where that space holds the run and in tcalc's own store otherwise.
.PHONY: test-tcalc-space
test-tcalc: test-tcalc-space
test-tcalc-space: $(BIN)
	@sh tests/tcalc/space_fixtures.sh $(abspath $(BIN)) $(TCALC_FIXTURES)

# Rules stated in a module, compiled by rulec to Transform programs and to C
# (tcalc_compiled.c). The matcher plan checker is a separate program.
TCALC_CATALOGUE_SRC = $(TCALC_CORE_SRC) $(addprefix native/tcalc/,tcalc_compiled.c tcalc_binary.c)
TCALC_MATCHER_CHECK ?= $(shell command -v tcalc_check_matcher_plan 2>/dev/null)
.PHONY: test-tcalc-catalogues
test-tcalc: test-tcalc-catalogues
test-tcalc-catalogues: $(BIN) $(RULEC_BIN) $(TCALC_CATALOGUE_SRC) $(TCALC_HEADERS) $(TCALC_LINK)
	python3 -B tests/tcalc/check_catalogues.py "$(abspath $(BIN))" $(RULEC_BIN) --cc "$(CC)" \
		$(if $(TCALC_MATCHER_CHECK),--plan-checker "$(TCALC_MATCHER_CHECK)") --link $(TCALC_CATALOGUE_SRC) $(TCALC_LINK)

# This executable exercises native scoped substitution with the decision
# solver and the query engine absent, including their headers.
TCALC_CAPTURE_TEST := $(TCALC_TEST_DIR)/scoped-capture
$(TCALC_CAPTURE_TEST): tests/tcalc/scoped_capture.c $(TCALC_CORE) native/tcalc/tcalc_memory.c native/tcalc/tcalc_digits.c native/tcalc/tcalc_binder.c native/tcalc/tcalc_derivation.c native/tcalc/tcalc_reflection.c $(TCALC_UNIT) $(TCALC_HEADERS) | $(TCALC_TEST_DIR)
	$(CC) $(TCALC_TEST_CFLAGS) -Inative/tcalc -ffunction-sections -fdata-sections -Wl,--gc-sections \
		$< $(TCALC_CORE) native/tcalc/tcalc_memory.c native/tcalc/tcalc_digits.c native/tcalc/tcalc_binder.c native/tcalc/tcalc_derivation.c native/tcalc/tcalc_reflection.c -o $@
.PHONY: test-tcalc-scoped-capture
test-tcalc-scoped-capture: $(TCALC_CAPTURE_TEST)
	$(TCALC_CAPTURE_TEST)
test-tcalc-higher-order: test-tcalc-scoped-capture

TCALC_STEP_TEST = $(TCALC_TEST_DIR)/step-reuse-$(BUILD_OBJ_TAG)
$(TCALC_STEP_TEST): tests/tcalc/tcalc_step_reuse_test.c $(BIN) | $(TCALC_TEST_DIR)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. $< $(FALLBACK_EVAL_TEST_LINK_OBJ) $(LDFLAGS) -Wl,--wrap=tc_read_program,--wrap=tc_rigid_head -o $@

.PHONY: test-tcalc-step-reuse
test-tcalc-step-reuse: $(TCALC_STEP_TEST)
	@$(TCALC_STEP_TEST)
test-tcalc-higher-order: test-tcalc-step-reuse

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
$(TCALC_STRICT_TEST): tests/tcalc/vericore.c $(TCALC_TABLE) $(TCALC_REF_BUILD_DIR)/tcalc_solver.o $(TCALC_DEEP_CALL) \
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

# The checked mode takes each decision to an image or to the host, with the
# images of the build and with only the first two.
TCALC_COVERAGE_TEST := $(TCALC_TEST_DIR)/verified-decision-coverage
$(TCALC_COVERAGE_TEST): $(TCALC_LINK)
$(TCALC_COVERAGE_TEST)-partial: $(addprefix $(TCALC_REF_BUILD_DIR)/,tcalc_solver.o tcalc_x86_core.o tcalc_x86_ext.o) $(TCALC_DEEP_CALL)
$(TCALC_COVERAGE_TEST) $(TCALC_COVERAGE_TEST)-partial: tests/tcalc/verified_decision_coverage.c $(TCALC_TABLE) | $(TCALC_TEST_DIR)
	$(CC) -std=c11 -O2 -Wall -Wextra -Werror -I$(TCALC_REF_DIR) $(TCALC_TABLE_CFLAGS) $^ -o $@
.PHONY: test-tcalc-decision-coverage
test-tcalc: test-tcalc-decision-coverage
test-tcalc-decision-coverage: $(TCALC_COVERAGE_TEST) $(TCALC_COVERAGE_TEST)-partial
	$(TCALC_COVERAGE_TEST)
	$(TCALC_COVERAGE_TEST)-partial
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
# 10): readings, refusals, rulec's compiled lambda client against the reading on its cases, and the
# Megalodon kernel on recorded calls; and GSLT modules compiled to
# transform programs by their steps modulo their equations (lib/tcalc_gslt.metta, section 11):
# the runs of tests/tcalc/modules/gslt and its refusals.  The reading of the Megalodon
# kernel is checked in (tests/tcalc/modules/megalodon_kernel.tcalc), since its module is not in
# this tree (docs/tcalc.md, section 10, says where its text is); tcalc-modules-regenerate
# MEGALODON_MODULE=<path to MegalodonKernel.module> makes it again, and its first line names the
# module's SHA-256.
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

.PHONY: test-tcalc-cek-must
test-tcalc-cek-must: $(BIN)
	@mkdir -p "$(TCALC_TEST_DIR)"
	@$(abspath $(BIN)) tests/tcalc/modules/must/queries.metta > "$(TCALC_TEST_DIR)/cek-must.out"
	@diff -u tests/tcalc/modules/must/queries.expected "$(TCALC_TEST_DIR)/cek-must.out"

# A command-line module check includes these suites and scripts. Keep the
# aggregate free of recipes so the stage runner can share them with
# test-tcalc-scripts. The other module checks run together as before.
.PHONY: test-tcalc-module-library test-tcalc-binary-float
test-tcalc-modules: $(addprefix test-tcalc-suite-,$(TCALC_SUITES)) test-tcalc-binary-float
test-tcalc-modules: test-tcalc-script-compiler_layers test-tcalc-module-library
test-tcalc-binary-float: test-tcalc-script-binary_float
test-tcalc-script-binary_float: tests/tcalc/check_binary_float.py langdef/definitions/ho/BinaryFloat.module
test-tcalc-module-library: test-tcalc-cek-must test-tcalc-occurrence-answers

test-tcalc-module-library: test-tcalc-control-schemas
test-tcalc-control-schemas: $(BIN)
	@mkdir -p "$(TCALC_TEST_DIR)"
	@$(abspath $(BIN)) --lang petta tests/tcalc/control_publication.metta > "$(TCALC_TEST_DIR)/control-publication.out"
	@diff -u tests/tcalc/control_publication.expected "$(TCALC_TEST_DIR)/control-publication.out"

# A question about a collection with an unknown rest against the answers for every small value of it.
.PHONY: test-tcalc-unknown-rests
test-tcalc-module-library: test-tcalc-unknown-rests
test-tcalc-unknown-rests: $(BIN)
	@mkdir -p "$(TCALC_TEST_DIR)"
	@$(abspath $(BIN)) --lang petta --no-results tests/tcalc/unknown_rests.metta > "$(TCALC_TEST_DIR)/unknown-rests.out"
	@diff -u tests/tcalc/unknown_rests.expected "$(TCALC_TEST_DIR)/unknown-rests.out"
	@python3 -B tests/tcalc/check_unknown_rests.py "$(abspath $(BIN))" petta 1 20 "$(TCALC_TEST_DIR)/unknown-rests"

# A carrier with a unit but without flattening: its answers, and the maps from and to it.
.PHONY: test-tcalc-carrier-units
test-tcalc-module-library: test-tcalc-carrier-units
test-tcalc-carrier-units: $(BIN)
	@mkdir -p "$(TCALC_TEST_DIR)"
	@$(abspath $(BIN)) --lang petta --no-results tests/tcalc/carrier_units.metta > "$(TCALC_TEST_DIR)/carrier-units.out"
	@diff -u tests/tcalc/carrier_units.expected "$(TCALC_TEST_DIR)/carrier-units.out"

# A value that only the result of a rule names: a claim about one step settles it.
.PHONY: test-tcalc-asked-results
test-tcalc-module-library: test-tcalc-asked-results
test-tcalc-asked-results: $(BIN)
	@mkdir -p "$(TCALC_TEST_DIR)"
	@$(abspath $(BIN)) --lang petta --no-results tests/tcalc/asked_results.metta > "$(TCALC_TEST_DIR)/asked-results.out"
	@diff -u tests/tcalc/asked_results.expected "$(TCALC_TEST_DIR)/asked-results.out"

# Maps between rules that leave the rest of a collection open.
.PHONY: test-tcalc-rest-maps
test-tcalc-module-library: test-tcalc-rest-maps
test-tcalc-rest-maps: $(BIN)
	@mkdir -p "$(TCALC_TEST_DIR)"
	@$(abspath $(BIN)) --lang petta --no-results tests/tcalc/rest_maps.metta > "$(TCALC_TEST_DIR)/rest-maps.out"
	@diff -u tests/tcalc/rest_maps.expected "$(TCALC_TEST_DIR)/rest-maps.out"

# An inequality between collections with an open rest, in a rule.
.PHONY: test-tcalc-apart-open-rest
test-tcalc-module-library: test-tcalc-apart-open-rest
test-tcalc-apart-open-rest: $(BIN)
	@mkdir -p "$(TCALC_TEST_DIR)"
	@$(abspath $(BIN)) --lang petta tests/petta/tcalc_apart_open_rest_rewrite.metta > "$(TCALC_TEST_DIR)/apart-open-rest.out"
	@diff -u tests/petta/tcalc_apart_open_rest_rewrite.expected "$(TCALC_TEST_DIR)/apart-open-rest.out"

# Four small uses: a vote, a check for double votes, a library that grows, and
# secrets. Each has a wrong variant that has to be noticed.
TCALC_USES = voting double_votes growing_library secrets purses
.PHONY: test-tcalc-uses
test-tcalc-module-library: test-tcalc-uses
test-tcalc-uses: $(BIN)
	@mkdir -p "$(TCALC_TEST_DIR)"
	@set -e; for use in $(TCALC_USES); do \
		$(abspath $(BIN)) --lang petta examples/tcalc_$$use.metta > "$(TCALC_TEST_DIR)/use-$$use.out"; \
		diff -u examples/tcalc_$$use.expected "$(TCALC_TEST_DIR)/use-$$use.out"; \
	done
	@$(abspath $(BIN)) --lang tcalc examples/rho_in_one_transform.tcalc > "$(TCALC_TEST_DIR)/use-rho.out"
	@grep '^(outcome' "$(TCALC_TEST_DIR)/use-rho.out" | LC_ALL=C sort | diff -u examples/rho_in_one_transform.expected -

# Several premises about each member of a collection, and the proofs of them.
.PHONY: test-tcalc-member-premises
test-tcalc-module-library: test-tcalc-member-premises
test-tcalc-member-premises: $(BIN)
	@mkdir -p "$(TCALC_TEST_DIR)"
	@$(abspath $(BIN)) --lang petta --no-results tests/tcalc/member_premises.metta > "$(TCALC_TEST_DIR)/member-premises.out"
	@diff -u tests/tcalc/member_premises.expected "$(TCALC_TEST_DIR)/member-premises.out"

.PHONY: test-tcalc-replacement-in-extended
test-tcalc-module-library: test-tcalc-replacement-in-extended
test-tcalc-replacement-in-extended: $(BIN)
	@mkdir -p "$(TCALC_TEST_DIR)"
	@set -e; for language in petta he; do for profile in "" "--profile extended"; do \
		$(abspath $(BIN)) --lang $$language $$profile --no-results tests/tcalc/replacement_in_extended.metta \
			> "$(TCALC_TEST_DIR)/replacement-in-extended.out"; \
		diff -u tests/tcalc/replacement_in_extended.expected "$(TCALC_TEST_DIR)/replacement-in-extended.out"; \
	done; done

# The library of syntax trees that the compiler of modules is built on, in both dialects.
.PHONY: test-lib-ast
SUITE_CORRECTNESS_GATES += test-lib-ast
test-lib-ast: $(BIN)
	@python3 tools/library_spelling.py lib/lib_ast.metta lib/petta/lib_ast.metta --check
	@python3 tests/ast/test_lib_ast.py --cetta $(abspath $(BIN)) --skip-bench

# That library and the layers of the compiler (lib/gslt/README.md).
.PHONY: test-tcalc-compiler-layers
test-tcalc-module-library: test-lib-ast
test-tcalc-compiler-layers: test-lib-ast test-tcalc-script-compiler_layers

.PHONY: test-tcalc-modules tcalc-modules-regenerate
SUITE_CORRECTNESS_GATES += test-tcalc-modules
test-tcalc-module-library: $(BIN)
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
# Two makes can need the library at the same time, as the tests do that build
# another CeTTa. Each makes its own parts and then moves the archive into place.
TCALC_GUEST_PARTS := $(TCALC_GUEST_BUILD)/$(shell mktemp -u parts.XXXXXX)
TCALC_HOST_GUEST_INPUTS := $(addprefix $(TCALC_GUEST_ROOT)/,guest-providers.mk tcalc.c tcalc.h tc_guest.h dk_guest.h tc_stack_guard.h \
  mg_tcalc.c mg_live.inc mg_state.inc mg_provider.inc mg_content.inc mg_index.inc mg_setmm_types.inc tc_sha256.h \
  dk_tcalc.c dk_live.inc dk_state.inc dk_provider.inc dk_rule_equality.inc dk_rule_obligations.inc compiled/ordinary_flat_cesta_runtime.S \
  compiled/ordinary_flat_cesta_linked.text compiled/ordinary_flat_cesta.h compiled/ordinary_flat_adapter.h tisa/tc_theory_inspect.h)
$(TCALC_HOST_GUEST_ARCHIVE): export GUEST_CFLAGS := $(GUEST_CFLAGS)
$(TCALC_HOST_GUEST_ARCHIVE): $(TCALC_HOST_GUEST_INPUTS) native/tcalc/tc_guest.h $(TCALC_VENDOR_LOCK) | check-tcalc-vendor
	cmp native/tcalc/tc_guest.h $(TCALC_GUEST_ROOT)/tc_guest.h
	$(MAKE) -C $(TCALC_GUEST_ROOT) -f guest-providers.mk CC="$(CESTA_NATIVE_CC)" \
		$(if $(filter command,$(origin CPPFLAGS)),,CPPFLAGS=) GUEST_BUILD="$(TCALC_GUEST_PARTS)" \
		"$(TCALC_GUEST_PARTS)/$(@F)"
	mv -f "$(TCALC_GUEST_PARTS)/$(@F)" "$@"
	$(RM) -r "$(TCALC_GUEST_PARTS)"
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
	python3 tests/tcalc/test_dedukti_source.py --cetta "$(BIN)" --stock-dk "$(STOCK_DEDUKTI)" --language relay

test-tcalc-live-guests: $(BIN)
	python3 tests/tcalc/test_live_guests.py --cetta "$(BIN)" --tcalc "$(TCALC_GUEST_ROOT)" $(TCALC_TEST_DIALECTS)

# Inspect the actual configuration, including the private guest link. Development comparisons build the pinned call source
# separately. The production inventory does not require that file.
.PHONY: audit-transform-link
audit-transform-link: $(BIN) tools/transform_link.py
	@python3 -B tools/transform_link.py "$(BIN)" --solver $(TCALC_SOLVER) \
		--guests $(TCALC_HOST_GUEST_ARCHIVE) $(TCALC_GUEST_ARCHIVE) \
		--services $(TCALC_INFERENCE) $(filter native/tcalc/tcalc_scoped.% native/tcalc/tcalc_binder.%,$(CONFIG_BIN_OBJ)) \
		--objects $(CONFIG_BIN_OBJ)

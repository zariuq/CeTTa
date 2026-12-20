# Native Megalodon: kernel unit tests, replay tools, and the MeTTa examples
# run in HE and in PeTTa (tests/megalodon).  Included at the end of the
# Makefile, after $(BIN) is defined.
#
#   make test-megalodon             kernel units, MeTTa examples and the seal
#                                   contract, each in HE and PeTTa
#   make test-megalodon-sanitized   kernel units under ASan/UBSan, with
#                                   allocation-failure injection
#   make test-megalodon-tsan        the concurrency contract under TSan
#   make megalodon-tools            mg_replay and mg_diff (export replay and
#                                   the lazy/reference conversion differential)
#
# The kernel itself (everything but the CeTTa adapter) builds without CeTTa,
# so its tests do too.

MEGALODON_TEST_DIR ?= runtime/megalodon
MEGALODON_GSLT_READER_DEPS = $(MEGALODON_GSLT_NATIVE_C) $(MEGALODON_GSLT_READER_NAMES) \
	native/megalodon/mg_gslt_reader.c native/megalodon/mg_gslt_reader.h \
	native/rule_runtime/rc_rt.c native/rule_runtime/rc_rt.h \
	native/rule_components/rc_atoms.c native/rule_components/rc_atoms.h src/byte_source.h src/byte_file.h src/utf8.h
MEGALODON_KERNEL_SRC = $(filter-out native/megalodon/mg_atom.c native/megalodon/mg_cetta_module.c,$(MEGALODON_SRC)) \
	$(MEGALODON_GSLT_READER_SRC) $(MEGALODON_COMPILED_KERNEL_SRC) $(MEGALODON_ABY_SRC) $(CHECKED_SRC)
MEGALODON_COMPILED_KERNEL_API = mg_ck_new mg_ck_free mg_ck_for_theory mg_ck_item_check \
	mg_ck_item_check_deps mg_ck_check_theorem_proof mg_ck_check_theorem_proof_deps \
	mg_ck_known_meta mg_ck_infer mg_ck_isprop mg_ck_conv \
	mg_ck_conv_typed mg_ck_tm_nf mg_ck_tm_normalize mg_ck_infer_proof \
	mg_ck_stats mg_ck_stats_reset mg_ck_set_timing mg_ck_dump_profile mg_ck_lcf_step
MEGALODON_COMPILED_KERNEL_DEPS = $(MEGALODON_COMPILED_KERNEL_NAMES) $(MEGALODON_ABY_DEPS) \
	native/megalodon/mg_compiled_kernel.c native/megalodon/mg_compiled_kernel.h \
	native/megalodon/mg_binder_kernel.c native/megalodon/mg_binder_kernel.h \
	native/megalodon/generated/mg_binder_gen.c native/megalodon/generated/mg_binder_gen.h \
	native/megalodon/mg_paper_kernel.c native/megalodon/mg_paper_kernel.h \
	native/megalodon/generated/mg_paper_gen.c native/megalodon/generated/mg_paper_gen.h \
	native/megalodon/mg_host_views.inc \
	native/megalodon_module/generated/mgk_module.c native/megalodon_module/generated/mgk_module_ids.h \
	native/rule_runtime/rc_rt.c native/rule_runtime/rc_rt.h \
	native/rule_components/rc_bytes.c native/rule_components/rc_intern.c \
	native/rule_components/rc_memo.c native/rule_components/rc_order.c \
	native/rule_components/rc_set.c native/rule_components/rc_table.c \
	native/rule_module/rc_kernel_mode.h native/rule_module/rc_kernel_host.h \
	native/rule_module/rc_kernel_host.c native/rule_module/rc_kernel_instance.inc \
	$(wildcard native/rule_components/*.h) $(CHECKED_DEPS)
MGABY_GEN = native/megalodon_aby_module/generated
MGABY_RULEC_OUTPUTS = $(MGABY_GEN)/mgaby_module.c $(MGABY_GEN)/mgaby_module_ids.h $(MGABY_GEN)/MegalodonAbySearch.dag $(MGABY_GEN)/census.txt
$(MGABY_RULEC_OUTPUTS) &: $(MGABY_GEN)/MegalodonAbySearch.wire native/megalodon_aby_module/mgaby.bindings $(RULEC_TRACKED_DEPS) | $(RULEC_BIN) $(RULEC_VALIDATE_BIN)
	$(call rulec_tracked_module,$(MGABY_GEN),MegalodonAbySearch,mgaby_module.c,mgaby_module_ids.h,--functional --bindings native/megalodon_aby_module/mgaby.bindings)
MEGALODON_ABY_API = mg_aby_compiled_run
MEGALODON_ABY_DEPS = $(MEGALODON_ABY_NAMES) \
	native/megalodon/mg_aby_compiled.c native/megalodon/mg_aby_compiled.h \
	native/megalodon_aby_module/generated/mgaby_module.c \
	native/megalodon_aby_module/generated/mgaby_module_ids.h \
	native/rule_runtime/rc_rt.c native/rule_runtime/rc_rt.h \
	native/rule_components/rc_bytes.c native/rule_components/rc_intern.c \
	native/rule_components/rc_memo.c native/rule_components/rc_order.c \
	native/rule_components/rc_set.c native/rule_components/rc_table.c \
	native/rule_module/rc_kernel_host.h native/rule_module/rc_kernel_host.c \
	native/rule_module/rc_kernel_instance.inc \
	$(wildcard native/rule_components/*.h)
MEGALODON_HEADERS = $(wildcard native/megalodon/*.h) native/rule_module/rc_hole_ledger.h \
	native/megalodon/mg_infer.inc native/megalodon/mg_prove.inc src/proof_program.h \
	native/rule_components/rc_tcalc_binder.h native/rule_components/rc_tcalc_strategy.h \
	native/rule_components/rc_tcalc_strategy_projection.h native/ranked_comparison_provider_v1.h
MEGALODON_TEST_CFLAGS ?= -O2 -g -std=c11 -Wall -Wextra -Wpedantic -Werror -D_GNU_SOURCE -pthread
# The sanitized units also inject allocation failure at every allocation
# site they exercise (MG_TEST_HOOKS).
MEGALODON_SANITIZE_CFLAGS ?= -O1 -g -std=c11 -Wall -Wextra -Wpedantic -Werror -D_GNU_SOURCE -pthread \
	-DMG_TEST_HOOKS -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer
MEGALODON_UNITS = test_mg_core test_mg_session test_mg_conv test_mg_lazy test_mg_threads
MG_STREAM_TEST = $(MEGALODON_TEST_DIR)/test_mg_stream
MEGALODON_TOOLS = mg_replay mg_diff
MEGALODON_METTA_TESTS = $(sort $(basename $(notdir $(wildcard tests/megalodon/metta/*.metta))))
# Files the MeTTa examples write (mg_library saves a library here).
MEGALODON_METTA_SCRATCH ?= runtime/megalodon-test

$(MEGALODON_TEST_DIR):
	mkdir -p $@

$(addprefix $(MEGALODON_TEST_DIR)/,$(MEGALODON_UNITS) $(MEGALODON_TOOLS)): \
		$(MEGALODON_TEST_DIR)/%: tests/megalodon/%.c $(MEGALODON_KERNEL_SRC) $(MEGALODON_HEADERS) \
		$(MEGALODON_GSLT_READER_DEPS) $(MEGALODON_COMPILED_KERNEL_DEPS) | $(MEGALODON_TEST_DIR)
	$(CC) $(MEGALODON_TEST_CFLAGS) -I. -Inative/megalodon $< $(MEGALODON_KERNEL_SRC) -o $@

$(addprefix $(MEGALODON_TEST_DIR)/,$(addsuffix _sanitized,$(MEGALODON_UNITS))): \
		$(MEGALODON_TEST_DIR)/%_sanitized: tests/megalodon/%.c $(MEGALODON_KERNEL_SRC) $(MEGALODON_HEADERS) \
		$(MEGALODON_GSLT_READER_DEPS) $(MEGALODON_COMPILED_KERNEL_DEPS) | $(MEGALODON_TEST_DIR)
	$(CC) $(MEGALODON_SANITIZE_CFLAGS) -I. -Inative/megalodon $< $(MEGALODON_KERNEL_SRC) -o $@

# Borrowed theory handles are exercised against the ordinary Megalodon LCF.
MG_LIVE_GUEST_TEST_SRC = tests/megalodon/test_mg_live_guest.c native/megalodon/mg_live_guest.c
$(MEGALODON_TEST_DIR)/test_mg_live_guest: $(MG_LIVE_GUEST_TEST_SRC) $(MEGALODON_KERNEL_SRC) $(MEGALODON_HEADERS) native/tcalc/tc_guest.h $(MEGALODON_COMPILED_KERNEL_DEPS) $(MEGALODON_GSLT_READER_DEPS) | $(MEGALODON_TEST_DIR)
	$(CC) $(MEGALODON_TEST_CFLAGS) -I. -Inative/megalodon $(MG_LIVE_GUEST_TEST_SRC) $(MEGALODON_KERNEL_SRC) -o $@

$(MEGALODON_TEST_DIR)/test_mg_paper_admission: tests/megalodon/test_mg_paper_admission.c \
		native/megalodon/generated/mg_paper_gen.c native/megalodon/generated/mg_paper_gen.h \
		native/rule_components/rc_tcalc_binder.h native/rule_components/rc_tcalc_strategy.h \
		native/rule_components/rc_tcalc_strategy_projection.h native/ranked_comparison_provider_v1.h | $(MEGALODON_TEST_DIR)
	$(CC) $(MEGALODON_TEST_CFLAGS) -DRC_CHECK_BINDERS -I. -Inative/megalodon $(filter %.c,$^) -o $@

.PHONY: test-megalodon-live-guest test-megalodon-paper-admission
test-megalodon-live-guest: $(MEGALODON_TEST_DIR)/test_mg_live_guest
	$(MEGALODON_TEST_DIR)/test_mg_live_guest

test-megalodon-paper-admission: $(MEGALODON_TEST_DIR)/test_mg_paper_admission
	$(MEGALODON_TEST_DIR)/test_mg_paper_admission

test-megalodon-core: test-megalodon-live-guest test-megalodon-paper-admission

.PHONY: test-megalodon test-megalodon-core test-megalodon-sanitized test-megalodon-metta \
	megalodon-tools
megalodon-tools: $(addprefix $(MEGALODON_TEST_DIR)/,$(MEGALODON_TOOLS))

test-megalodon-core: $(addprefix $(MEGALODON_TEST_DIR)/,$(MEGALODON_UNITS))
	@set -e; for t in $(MEGALODON_UNITS); do ./$(MEGALODON_TEST_DIR)/$$t; done

test-megalodon-sanitized: $(MG_STREAM_TEST)_sanitized $(addprefix $(MEGALODON_TEST_DIR)/,$(addsuffix _sanitized,$(MEGALODON_UNITS)))
	$(MG_STREAM_TEST)_sanitized
	@set -e; for t in $(MEGALODON_UNITS); do ./$(MEGALODON_TEST_DIR)/$${t}_sanitized; done

# The concurrency contract under ThreadSanitizer (needs a compiler with a
# TSan runtime, e.g. CC=gcc).
MEGALODON_TSAN_CFLAGS ?= -O1 -g -std=c11 -Wall -Wextra -Wpedantic -Werror -D_GNU_SOURCE -pthread \
	-fsanitize=thread
$(MEGALODON_TEST_DIR)/test_mg_threads_tsan: tests/megalodon/test_mg_threads.c $(MEGALODON_KERNEL_SRC) \
		$(MEGALODON_HEADERS) $(MEGALODON_GSLT_READER_DEPS) $(MEGALODON_COMPILED_KERNEL_DEPS) | $(MEGALODON_TEST_DIR)
	$(CC) $(MEGALODON_TSAN_CFLAGS) -I. -Inative/megalodon $< $(MEGALODON_KERNEL_SRC) -o $@

.PHONY: test-megalodon-tsan
test-megalodon-tsan: $(MEGALODON_TEST_DIR)/test_mg_threads_tsan
	./$(MEGALODON_TEST_DIR)/test_mg_threads_tsan 8 4000

# Each example has its own output directory and expected answers in HE and
# PeTTa. Preserve failed-run evidence and permit concurrent test invocations.
define megalodon_dual_lane
	@set -eu; \
	work_root=$$(mktemp -d "$(MEGALODON_METTA_SCRATCH).XXXXXX"); \
	python3 tests/megalodon/run_examples.py "$$work_root/runs" "$(abspath $(BIN))" --group $(1)
endef

test-megalodon-metta: $(BIN)
	$(call megalodon_dual_lane,megalodon)

# The shared seal layer (lib_seal) against its contract.
SEAL_METTA_TESTS = $(sort $(basename $(notdir $(wildcard tests/seal/*.metta))))
.PHONY: test-seal
test-seal: $(BIN)
	$(call megalodon_dual_lane,seal)

# Reading documents for the evaluator (mg_source.h): the presentations of
# langdef/megalodon compiled to C, their items made into the evaluator's
# parse trees (native/megalodon/mg_gslt_reader.c).  The fixtures carry
# Megalodon's own readings (tests/megalodon/source_reader: FILE.items, and
# FILE.err, the refusal, empty when Megalodon reads the file to the end).
# The corpus targets, which need a Megalodon checkout, are in mk/external.mk.
MG_SOURCE_DUMP = $(MEGALODON_TEST_DIR)/mg-source-dump

$(MG_SOURCE_DUMP): tests/megalodon/mg_source_dump.c $(MEGALODON_GSLT_READER_SRC) $(MEGALODON_GSLT_READER_DEPS) \
		native/megalodon/mg_source.h | $(MEGALODON_TEST_DIR)
	$(CC) $(MEGALODON_TEST_CFLAGS) -I. -Inative/megalodon $< $(MEGALODON_GSLT_READER_SRC) -o $@

$(MG_STREAM_TEST)_sanitized: private MEGALODON_TEST_CFLAGS = $(MEGALODON_SANITIZE_CFLAGS)
$(MG_STREAM_TEST) $(MG_STREAM_TEST)_sanitized: tests/megalodon/test_mg_stream.c $(MEGALODON_GSLT_READER_SRC) $(MEGALODON_GSLT_READER_DEPS) \
		native/megalodon/mg_source.h | $(MEGALODON_TEST_DIR)
	$(CC) $(MEGALODON_TEST_CFLAGS) -I. -Inative/megalodon $< $(MEGALODON_GSLT_READER_SRC) -o $@

.PHONY: test-megalodon-source test-megalodon-gslt
test-megalodon-source: $(MG_SOURCE_DUMP) $(MG_STREAM_TEST)
	@bash tests/megalodon/run_source_reader_fixtures.sh $(MG_SOURCE_DUMP)
	$(MG_STREAM_TEST)

# Document evaluation (native/megalodon/mg_elab.c, mg_proof.c): megalodon.ml's
# items over interpret.ml's elaboration, with Megalodon's identities and
# Proofgold ids, and its tactic engine with megaauto.  mg-sexprinfo prints
# what `megalodon -sexprinfo` prints.  The fixtures
# (tests/megalodon/elab) carry Megalodon's recorded output, failures
# included.
MG_SEXPRINFO = $(MEGALODON_TEST_DIR)/mg-sexprinfo
MG_CHECK = $(MEGALODON_TEST_DIR)/mg-check

$(MG_SEXPRINFO): tests/megalodon/mg_sexprinfo.c $(MEGALODON_KERNEL_SRC) $(MEGALODON_HEADERS) \
		$(MEGALODON_GSLT_READER_DEPS) $(MEGALODON_COMPILED_KERNEL_DEPS) native/megalodon/mg_upstream_tables.inc | $(MEGALODON_TEST_DIR)
	$(CC) $(MEGALODON_TEST_CFLAGS) -I. -Inative/megalodon $< $(MEGALODON_KERNEL_SRC) -o $@

# mg-check: the verdict of the native kernel on a document (what is verified,
# under which of the document's axioms).
$(MG_CHECK): tests/megalodon/mg_check.c native/megalodon/mg_cli.c $(MEGALODON_KERNEL_SRC) $(MEGALODON_HEADERS) $(MEGALODON_GSLT_READER_DEPS) \
		$(MEGALODON_COMPILED_KERNEL_DEPS) native/megalodon/mg_upstream_tables.inc | $(MEGALODON_TEST_DIR)
	$(CC) $(MEGALODON_TEST_CFLAGS) -DRC_COUNT -I. -Inative/megalodon $< native/megalodon/mg_cli.c $(MEGALODON_KERNEL_SRC) -o $@

# Compare the native ABY operations with their authored rules on both verdict
# fixtures. The instrumentation belongs to the ABY instance in this executable.
MG_ABY_CHECKED_OBJ = $(MEGALODON_TEST_DIR)/mg_aby_checked.o
MG_ABY_CHECKED = $(MEGALODON_TEST_DIR)/mg-check-aby-native
$(MG_ABY_CHECKED_OBJ): $(MEGALODON_ABY_SRC) $(MEGALODON_ABY_DEPS) | $(MEGALODON_TEST_DIR)
	$(CC) $(MEGALODON_TEST_CFLAGS) -DRC_COUNT -DRC_CHECK_NATIVE -I. -Inative/megalodon -c $< -o $@

$(MG_ABY_CHECKED): tests/megalodon/mg_check.c native/megalodon/mg_cli.c $(MEGALODON_KERNEL_SRC) $(MEGALODON_HEADERS) $(MEGALODON_GSLT_READER_DEPS) \
		$(MEGALODON_COMPILED_KERNEL_DEPS) $(MG_ABY_CHECKED_OBJ) native/megalodon/mg_upstream_tables.inc | $(MEGALODON_TEST_DIR)
	$(CC) $(MEGALODON_TEST_CFLAGS) -DRC_COUNT -I. -Inative/megalodon $< native/megalodon/mg_cli.c \
		$(filter-out $(MEGALODON_ABY_SRC),$(MEGALODON_KERNEL_SRC)) $(MG_ABY_CHECKED_OBJ) -o $@

.PHONY: test-megalodon-aby-native
test-megalodon-aby-native: $(MG_ABY_CHECKED)
	bash tests/megalodon/run_verdict_fixtures.sh $< --native-aby

.PHONY: test-megalodon-elab test-megalodon-verdict test-megalodon-aby-contract
test-megalodon-elab: $(MG_SEXPRINFO)
	@bash tests/megalodon/run_elab_fixtures.sh $(MG_SEXPRINFO)

# The kernel's verdicts (mg-check): verified, assumed, admitted, aby, dependent,
# unfinished and out-of-budget theorems, with expected reports written from the
# verdict rules.
test-megalodon-verdict: $(MG_CHECK)
	@bash tests/megalodon/run_verdict_fixtures.sh $(MG_CHECK)

# Declared-search and publication contract for MegalodonAbyAgenda.module via
# lib/tcalc_gslt_control.metta (validates 5 provable goals publish; peirce and
# low-fuel runs do not publish).
test-megalodon-aby-contract: $(BIN)
	@out=$$("$(abspath $(BIN))" tests/megalodon/test_aby_control_contract.metta); \
	printf '%s\n' "$$out" | grep -qx '(published and_comm)' && \
	printf '%s\n' "$$out" | grep -qx '(published or_comm)' && \
	printf '%s\n' "$$out" | grep -qx '(published iff_trans)' && \
	printf '%s\n' "$$out" | grep -qx '(published eq_trans)' && \
	printf '%s\n' "$$out" | grep -qx '(published uses_hint)' && \
	printf '%s\n' "$$out" | grep -qx '(not-published peirce (observed no))' && \
	printf '%s\n' "$$out" | grep -qx '(not-published fuel_exhausted (observed unknown (bound fuel)))' && \
	echo 'PASS: MegalodonAbyAgenda tcalc_gslt_control publication contract (7/7)'

# The same syntax as GSLT presentations (langdef/megalodon, generated by
# tools/generate_megalodon_gslt_v1.py), compiled to one PeTTa program that
# CeTTa runs on the fixtures; every file reads as Megalodon reads it.
MEGALODON_GSLT_SOURCES = $(addprefix langdef/megalodon/,lexical_v1.metta \
	notation_environment_v1.metta term_parser_v1.metta document_v1.metta \
	proof_script_v1.metta source_fold_v1.metta)
MEGALODON_GSLT_PROGRAM = $(MEGALODON_TEST_DIR)/megalodon_reader_v1.petta.metta
MEGALODON_GSLT_ENTRY_MODES = --closed-entry-mode MgNextTokenV1:10 \
	--closed-entry-mode MgLexV1:10 \
	--closed-entry-mode MgReaderStartV1:10 \
	--closed-entry-mode MgReaderNextFileV1:110 \
	--closed-entry-mode MgReadItemV1:10 \
	--closed-entry-mode MgReadDocumentV1:10 \
	--closed-entry-mode MgReadWithSignaturesV1:110
# The same presentations compiled to C (petta-direct --target c: the
# relations read as a rule module that rulec compiles; its decision DAGs and
# code checked by rulec_validate), linked into CeTTa as one instance of the
# rule runtime with the reader around it (MEGALODON_GSLT_READER_SRC), whose
# global names but the reader's API get the prefix mgr_; and a reader tool
# around them (tests/megalodon/mg_gslt_native.c).
MG_GSLT_NATIVE = $(MEGALODON_TEST_DIR)/mg-gslt-native
MEGALODON_GSLT_READER_API = mg_gslt_file_bytes mg_gslt_node mg_gslt_child mg_gslt_read_tokens \
	mg_source_read_items mg_gslt_reader_work mg_gslt_reader_trace mg_source_new mg_source_free \
	mg_source_set_input mg_source_set_document mg_source_position mg_source_error mg_source_next mg_source_complete \
	mg_gslt_source_tokens mg_source_result


# The ordinary, stats and sanitizer builds can all need these files. Build
# and validate privately: nobody reads a compiler's temporary output or an
# unprefixed probe header. Each published file is complete. A failed or
# interrupted make must not delete a sibling make's published result.
.PRECIOUS: $(MEGALODON_GSLT_PROGRAM) $(MEGALODON_GSLT_NATIVE_C) $(MEGALODON_GSLT_READER_NAMES)

$(MEGALODON_GSLT_PROGRAM): $(GSLT_GROUND_RELATIONS_V1) $(CETTA_PETTA_GROUND_RELATIONS_V1) \
		$(MEGALODON_GSLT_SOURCES) $(LANGDEF_COMPILER_V1_BIN) native/megalodon/test.mk | $(MEGALODON_TEST_DIR)
	@set -eu; \
	work=$$(mktemp -d "$(dir $@).reader.XXXXXX"); \
	trap 'rm -rf -- "$$work"' EXIT; \
	$(LANGDEF_COMPILER_V1_BIN) petta-direct \
		--source $(GSLT_GROUND_RELATIONS_V1) \
		--source $(CETTA_PETTA_GROUND_RELATIONS_V1) \
		$(foreach source,$(MEGALODON_GSLT_SOURCES),--source $(source)) \
		$(MEGALODON_GSLT_ENTRY_MODES) --out "$$work/$(notdir $@)" >/dev/null; \
	mv -- "$$work/$(notdir $@)" "$@"

$(MEGALODON_GSLT_NATIVE_C): $(GSLT_GROUND_RELATIONS_V1) $(CETTA_PETTA_GROUND_RELATIONS_V1) \
		$(MEGALODON_GSLT_SOURCES) $(LANGDEF_COMPILER_V1_BIN) $(RULEC_VALIDATE_BIN) native/megalodon/test.mk
	@mkdir -p $(dir $@)
	@set -eu; \
	work=$$(mktemp -d "$(dir $@).reader.XXXXXX"); \
	trap 'rm -rf -- "$$work"' EXIT; \
	out="$$work/$(notdir $@)"; \
	$(LANGDEF_COMPILER_V1_BIN) petta-direct --target c \
		--source $(GSLT_GROUND_RELATIONS_V1) \
		--source $(CETTA_PETTA_GROUND_RELATIONS_V1) \
		$(foreach source,$(MEGALODON_GSLT_SOURCES),--source $(source)) \
		$(MEGALODON_GSLT_ENTRY_MODES) --out "$$out" >/dev/null; \
	$(RULEC_VALIDATE_BIN) "$$out.wire" "$$out.dag" "$$out" >/dev/null; \
	for f in wire dag census bindings; do test -f "$$out.$$f"; done; \
	for f in wire dag census bindings; do mv -- "$$out.$$f" "$@.$$f"; done; \
	mv -- "$$out" "$@"

$(MEGALODON_GSLT_READER_NAMES): native/megalodon/mg_reader_instance.c tools/rulec/instance_names.sh native/megalodon/test.mk \
		$(filter-out $(MEGALODON_GSLT_READER_NAMES),$(MEGALODON_GSLT_READER_DEPS))
	@mkdir -p $(dir $@)
	@set -eu; \
	work=$$(mktemp -d "$(dir $@).reader.XXXXXX"); \
	trap 'rm -rf -- "$$work"' EXIT; \
	mkdir -p "$$work/$(dir $@)"; \
	cp "$(MEGALODON_GSLT_NATIVE_C)" "$$work/$(MEGALODON_GSLT_NATIVE_C)"; \
	sh tools/rulec/instance_names.sh native/megalodon/mg_reader_instance.c "$$work/$@" mgr_ "$(MEGALODON_GSLT_READER_API)" \
		-O0 -std=c11 -D_GNU_SOURCE -pthread -I"$$work" -I. -Inative/megalodon >/dev/null; \
	mv -- "$$work/$@" "$@"

$(foreach variant,o stage0.o runtime-stats.o,native/megalodon/mg_reader_instance.$(BUILD_OBJ_TAG).$(variant)): \
		$(MEGALODON_GSLT_READER_DEPS)

# Compiled MegalodonKernel.module instance (mg_kernel_instance.c): prefixed
# internal names (mgck_*) so it links cleanly beside the compiled reader (mgr_*)
# and CeTTa's other rule modules (mgk_*, hol_*).
.PRECIOUS: $(MEGALODON_COMPILED_KERNEL_NAMES)

$(MEGALODON_COMPILED_KERNEL_NAMES): native/megalodon/mg_kernel_instance.c tools/rulec/instance_names.sh native/megalodon/test.mk \
		$(filter-out $(MEGALODON_COMPILED_KERNEL_NAMES),$(MEGALODON_COMPILED_KERNEL_DEPS))
	@mkdir -p $(dir $@)
	@set -eu; \
	work=$$(mktemp -d "$(dir $@).kernel.XXXXXX"); \
	trap 'rm -rf -- "$$work"' EXIT; \
	mkdir -p "$$work/$(dir $@)"; \
	sh tools/rulec/instance_names.sh native/megalodon/mg_kernel_instance.c "$$work/$@" mgck_ "$(MEGALODON_COMPILED_KERNEL_API)" \
		-O0 -std=c11 -D_GNU_SOURCE -DRC_COUNT -pthread -I"$$work" -I. -Inative/megalodon >/dev/null; \
	mv -- "$$work/$@" "$@"

$(foreach variant,o stage0.o runtime-stats.o,native/megalodon/mg_kernel_instance.$(BUILD_OBJ_TAG).$(variant)): \
		$(MEGALODON_COMPILED_KERNEL_DEPS)

# Compiled MegalodonAbySearch.module instance (mg_aby_instance.c): prefixed
# internal names (mgaby_*) so it links cleanly beside mgck_* (kernel) and mgr_* (reader).
.PRECIOUS: $(MEGALODON_ABY_NAMES)

$(MEGALODON_ABY_NAMES): native/megalodon/mg_aby_instance.c tools/rulec/instance_names.sh native/megalodon/test.mk \
		$(filter-out $(MEGALODON_ABY_NAMES),$(MEGALODON_ABY_DEPS))
	@mkdir -p $(dir $@)
	@set -eu; \
	work=$$(mktemp -d "$(dir $@).aby.XXXXXX"); \
	trap 'rm -rf -- "$$work"' EXIT; \
	mkdir -p "$$work/$(dir $@)"; \
	sh tools/rulec/instance_names.sh native/megalodon/mg_aby_instance.c "$$work/$@" mgaby_ "$(MEGALODON_ABY_API)" \
		-O0 -std=c11 -D_GNU_SOURCE -DRC_COUNT -DRC_CHECK_NATIVE -pthread -I"$$work" -I. -Inative/megalodon >/dev/null; \
	mv -- "$$work/$@" "$@"

$(foreach variant,o stage0.o runtime-stats.o,native/megalodon/mg_aby_instance.$(BUILD_OBJ_TAG).$(variant)): \
		$(MEGALODON_ABY_DEPS)

$(MG_GSLT_NATIVE): tests/megalodon/mg_gslt_native.c $(MEGALODON_GSLT_READER_SRC) $(MEGALODON_GSLT_READER_DEPS) \
		| $(MEGALODON_TEST_DIR)
	$(CC) -O2 -std=c11 -D_GNU_SOURCE -pthread -Wall -Wextra -Werror -I. -Inative/megalodon \
		$< $(MEGALODON_GSLT_READER_SRC) -o $@

# The reader on the fixtures, tokens and items, as Megalodon reads them; and
# its traces (--trace): each step's derivation checked by rulec_tracecheck
# against the module's rules, the readings equal to those of a run without.
MEGALODON_GSLT_BOUNDARY_INPUTS = $(addprefix tests/megalodon/source_reader/, \
	positive_scoped_forms.mg eof_inside_item.mg neg_set_without_bound.mg neg_unlexable_char.mg)
MEGALODON_GSLT_NATIVE_INPUTS = $(MEGALODON_GSLT_BOUNDARY_INPUTS) \
	$(wildcard tests/langdef/megalodon/bytes_*.mg)
.PHONY: test-megalodon-gslt-native
test-megalodon-gslt-native: $(MG_GSLT_NATIVE) $(RULEC_TRACECHECK_BIN)
	@for mode in tokens items; do \
		python3 tests/megalodon/compare_gslt_reader.py --engine native --native $(MG_GSLT_NATIVE) \
			--mode $$mode --expected --work $(MEGALODON_TEST_DIR)/gslt-native-$$mode \
			$(MEGALODON_GSLT_NATIVE_INPUTS) || exit 1; \
	done
	@python3 tests/megalodon/check_gslt_trace.py $(MG_GSLT_NATIVE) $(RULEC_TRACECHECK_BIN) \
		$(MEGALODON_GSLT_NATIVE_C).wire $(MEGALODON_TEST_DIR)/gslt-trace $(MEGALODON_GSLT_BOUNDARY_INPUTS)

.PHONY: showcase-megalodon-reader showcase-megalodon-gslt-fixtures
MEGALODON_SHOWCASE_INPUT ?= showcase/gslt/scoped_notation.mg
showcase-megalodon-reader: $(MG_GSLT_NATIVE)
	@$(MG_GSLT_NATIVE) --items "$(MEGALODON_SHOWCASE_INPUT)"

showcase-megalodon-gslt-fixtures: MEGALODON_GSLT_BOUNDARY_INPUTS = $(wildcard tests/megalodon/source_reader/*.mg)
test-megalodon-gslt showcase-megalodon-gslt-fixtures: $(BIN) $(MEGALODON_GSLT_PROGRAM)
	@python3 tools/generate_megalodon_gslt_v1.py --check
	@$(LANGDEF_COMPILER_V1_BIN) validate --manifest langdef/megalodon/langdef.metta
	@if grep 'gslt-binding-mode' $(MEGALODON_GSLT_PROGRAM) | grep -q 'functional=relational'; then \
		echo 'a Megalodon presentation lost its deterministic reading'; exit 1; \
	fi
	@for mode in tokens items; do \
		python3 tests/megalodon/compare_gslt_reader.py --cetta "$(abspath $(BIN))" \
			--program $(MEGALODON_GSLT_PROGRAM) --mode $$mode --expected \
			--work $(MEGALODON_TEST_DIR)/$@-$$mode $(MEGALODON_GSLT_BOUNDARY_INPUTS) || exit 1; \
	done

# The syntax presentations module by module (tests/langdef/megalodon/,
# named MODULE_CASE.mg as tests/langdef/mm0/ are): each fixture read by the
# PeTTa program in CeTTa and by the compiled reader, tokens and items, must
# give Megalodon's own readings recorded beside it (FILE.tokens,
# FILE.items, FILE.err), signatures from signatures.tsv.  The bytes_*
# fixtures hold bytes outside UTF-8, which Megalodon reads in strings and
# comments: the compiled reader reads them, while CeTTa reads a langdef's
# source as UTF-8 text, so they run on the compiled reader only.
MEGALODON_LANGDEF_DIR = tests/langdef/megalodon
MEGALODON_LANGDEF_MODULES = lexical notation term proof document whole_file
.PHONY: showcase-megalodon-langdef
showcase-megalodon-langdef: $(BIN) $(MEGALODON_GSLT_PROGRAM) $(MG_GSLT_NATIVE)
	@for mode in tokens items; do \
		out=$$(python3 tests/megalodon/compare_gslt_reader.py --engine native --native $(MG_GSLT_NATIVE) \
			--mode $$mode --expected --work $(MEGALODON_TEST_DIR)/langdef-native-$$mode \
			$(MEGALODON_LANGDEF_DIR)/bytes_*.mg) || { printf '%s\n' "$$out"; exit 1; }; \
		printf 'bytes native %s: %s\n' "$$mode" "$$(printf '%s\n' "$$out" | tail -1 | cut -d';' -f1)"; \
	done
	@for module in $(MEGALODON_LANGDEF_MODULES); do \
		for mode in tokens items; do \
			out=$$(python3 tests/megalodon/compare_gslt_reader.py --engine native --native $(MG_GSLT_NATIVE) \
				--mode $$mode --expected --includes $(MEGALODON_LANGDEF_DIR)/signatures.tsv \
				--root $(MEGALODON_LANGDEF_DIR) --work $(MEGALODON_TEST_DIR)/langdef-native-$$mode \
				$(MEGALODON_LANGDEF_DIR)/$${module}_*.mg) || { printf '%s\n' "$$out"; exit 1; }; \
			printf '%s native %s: %s\n' "$$module" "$$mode" "$$(printf '%s\n' "$$out" | tail -1 | cut -d';' -f1)"; \
			out=$$(python3 tests/megalodon/compare_gslt_reader.py --cetta "$(abspath $(BIN))" \
				--program $(MEGALODON_GSLT_PROGRAM) --mode $$mode --expected \
				--includes $(MEGALODON_LANGDEF_DIR)/signatures.tsv --root $(MEGALODON_LANGDEF_DIR) \
				--work $(MEGALODON_TEST_DIR)/langdef-cetta-$$mode $(MEGALODON_LANGDEF_DIR)/$${module}_*.mg) \
				|| { printf '%s\n' "$$out"; exit 1; }; \
			printf '%s cetta-petta %s: %s\n' "$$module" "$$mode" "$$(printf '%s\n' "$$out" | tail -1 | cut -d';' -f1)"; \
		done; \
	done

test-megalodon: test-megalodon-core test-megalodon-metta test-seal test-megalodon-source \
	test-megalodon-elab test-megalodon-verdict test-megalodon-gslt test-megalodon-gslt-native
SUITE_ASYMPTOTIC_GATES += test-megalodon-scaling

# The kernel's work on three generated workloads at sizes 0, N and 2N:
# doubling the size may at most double the counted work (kernel work units
# and the reader's relation calls), so a table that grows quadratically, as
# the notation tables did while they were lists, fails it.
.PHONY: test-megalodon-scaling
test-megalodon-scaling: $(MG_CHECK) $(BIN)
	@bash tests/megalodon/run_scaling.sh $(MG_CHECK) $(BIN)

# Requires the pinned TPTP SyntaxBNF source. Kept separate from the kernel
# tests because it constructs and checks the official parser artifacts.
.PHONY: test-megalodon-tptp
test-megalodon-tptp: $(BIN) prepare-tptp-compact-morphism-v1-body
	$(call megalodon_dual_lane,integration)

SUITE_CORRECTNESS_GATES += test-megalodon

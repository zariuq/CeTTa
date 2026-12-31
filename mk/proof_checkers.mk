# The kernels written in C as programs of their own, without the MeTTa languages. They take the options of
# cetta --lang lean, mm0, hol-light, megalodon and dedukti and give the same answers and exit status.
#
#   make cetta-lean               Lean's kernel, with its proofs for Metamath Zero
#   make cetta-proofs             the kernels of Lean, MM0, HOL Light, Megalodon and Dedukti
#   make test-proof-programs      the same answers as cetta on right and wrong files
#   make lean-frontend            Lean's own front end with our kernel, for ordinary Lean files
#
# If a kernel comes to need another file, the link fails until the file stands here.
LEAN_PROGRAM_SRC = native/proof_main.c $(filter-out native/lean/lean_cetta_module.c,$(filter native/lean/%,$(SRC))) \
	$(patsubst %,native/mm0/mm0_%.c,base holes mmb spec writer) \
	$(patsubst %,native/tcalc/tcalc_%.c,actions binder collection context core.export derivation digits enumeration \
		formation memory numbers pool prove scoped) \
	native/decimal_value_v1.c native/json_direct_v1.c native/rule_module/rc_hole_ledger.c \
	$(patsubst %,src/%.c,atom binding/frame_identity deep_call native_sha256 scalar_trie string_ops symbol u64_index)
PROOF_PROGRAM_SRC = $(LEAN_PROGRAM_SRC) native/mm0/mm0_cetta_module.c native/mm0/mm0_semantic.c src/seal.c \
	$(patsubst %,native/dedukti/dk_%.c,check cli keep read rules) \
	$(patsubst %,native/hol_light/hol_%.c,api cli core env export gc print qdag stream) \
	$(patsubst %,native/megalodon/mg_%.c,aby aby_instance cli conv elab front hash library ops pfg profiles proof \
		reader_instance rules run session sexpr store theory type_megaauto upstream)
proof_program_objects = $(patsubst %.c,%.$(BUILD_OBJ_TAG)$(if $(filter 1,$(ENABLE_RUNTIME_STATS)),.runtime-stats,).o,$(1))
cetta-lean: $(call proof_program_objects,$(LEAN_PROGRAM_SRC))
cetta-proofs: $(call proof_program_objects,$(PROOF_PROGRAM_SRC))
cetta-lean cetta-proofs: $(TCALC_ARCHIVE) $(TCALC_SOLVER_IMAGES)
	$(CC) $(CFLAGS) -o $@ $(filter-out %.a,$^) $(TCALC_ARCHIVE) -lm -pthread $(GMP_LDFLAGS)
-include $(patsubst %.o,%.d,$(call proof_program_objects,native/proof_main.c))

# Ordinary Lean files. The program is Lean's own front end, from the libraries of a release, with our kernel in the
# place of Lean's. It takes the options of `lean`, and it stands in a toolchain with which Lake builds projects.
#
#   make lean-frontend LEAN_TOOLCHAIN=DIR        DIR is a release of Lean 4.36 to 4.38, as elan installs it
#   make test-lean-frontend LEAN_TOOLCHAIN=DIR
LEAN_FRONTEND_DIR ?= runtime/lean-frontend
LEAN_FRONTEND = $(LEAN_FRONTEND_DIR)/toolchain/bin/lean
# A change of Lean release changes both the borrowed arguments and the
# libraries used by the shell. Recheck the interface even when none of
# the sources in the checkout changed.
ifneq ($(strip $(LEAN_TOOLCHAIN)),)
LEAN_FRONTEND_RELEASE := $(LEAN_FRONTEND_DIR)/release.identity
$(LEAN_FRONTEND_RELEASE): FORCE
	@sh tools/generated_artifact.sh record "$@" -- \
		"$(abspath $(LEAN_TOOLCHAIN))/bin/lean" "$(abspath $(LEAN_TOOLCHAIN))/include/lean/lean.h" \
		"$(abspath $(LEAN_TOOLCHAIN))/include/lean/version.h"
endif
.PHONY: lean-frontend test-lean-frontend test-cesta-lean-host
lean-frontend: $(LEAN_FRONTEND)
LEAN_BRIDGE_INPUTS = $(addprefix $(CESTA_SOURCE)/packages/lean/,cesta_lean.h cesta_lean.h.ownership declarations.lean \
		examples/frontend.h examples/frontend.h.ownership examples/CettaKernel.h examples/host.c.ownership)
LEAN_HOST_OBJECTS = $(addprefix $(LEAN_FRONTEND_DIR)/,kernel.o gate.o)
$(LEAN_FRONTEND) $(LEAN_HOST_OBJECTS) &: $(LEAN_FRONTEND_RELEASE) \
		$(addprefix native/lean/frontend/,CettaKernel.lean host.c gate.c judge.c objects.c objects.h compare.c \
		facts.c facts.h link.sh) $(LEAN_BRIDGE_INPUTS) $(CESTA_SOURCE)/protocols/ScopedCall.module $(CESTA) \
		$(call proof_program_objects,$(LEAN_PROGRAM_SRC)) $(TCALC_ARCHIVE) $(TCALC_SOLVER_IMAGES)
	CESTA_SOURCE="$(abspath $(CESTA_SOURCE))" sh native/lean/frontend/link.sh "$(LEAN_TOOLCHAIN)" $(LEAN_FRONTEND_DIR) "$(CC)" $(filter %.o,$^) $(TCALC_ARCHIVE)
LEAN_TEST_RUNNER ?= $(BIN)
test-cesta-lean-host: $(LEAN_FRONTEND) $(LEAN_HOST_OBJECTS) $(LEAN_TEST_RUNNER)
	$(abspath $(LEAN_TEST_RUNNER)) --quiet --lang petta --no-results cesta/tests/lean_host.metta \
		"$(abspath $(CESTA))" "$(abspath $(LEAN_TOOLCHAIN))" "$(abspath $(LEAN_FRONTEND_DIR))"

test-lean-frontend: $(LEAN_FRONTEND)
	@python3 -B tests/lean/frontend/check_frontend.py "$(abspath $(LEAN_FRONTEND_DIR))/toolchain"
	@python3 -B tests/lean/frontend/check_objects.py "$(abspath $(LEAN_FRONTEND_DIR))/toolchain"
	@python3 -B tests/lean/frontend/check_revisions.py "$(abspath $(LEAN_FRONTEND_DIR))/toolchain"
	@python3 -B tests/lean/frontend/check_server.py "$(abspath $(LEAN_FRONTEND_DIR))/toolchain"

.PHONY: test-proof-programs
test-all: test-proof-programs
test-proof-programs: cetta-lean cetta-proofs $(BIN)
	@sh tests/proof_checkers/programs.sh "$(abspath $(BIN))" "$(abspath cetta-lean)" "$(abspath cetta-proofs)"

# The programs that check proofs, compiled from the modules that define five logics (langdef). A program is the text
# of a module, compiled to the Transform calculus. Questions are appended to it, or a session loads it.
#
#   make proof-checkers               all programs, in runtime/checkers, and what reads the files that they check
#   make test-proof-checkers          a right and a wrong question to each of them
#   make test-proof-checker-session   what the commands share that check files
#   make test-proof-checker-reading   how they read a text, by a parser and by a program of the calculus
#   make test-proof-checker-texts     the grammars of these files as programs that derive the trees of texts
#   make test-proof-checker-modules   the modules are those of MeTTapedia, where theorems are proved about them;
#                                     needs METTAPEDIA_LEAN_ROOT
#
# The table names a program, its module and theory, and the Strategy block by which the module computes its judgments.
# Proof readers with supplied derivations request the inference declarations directly.
PROOF_CHECKER_DIR ?= runtime/checkers

.PHONY: test-relay-shared-tactic
test-relay-shared-tactic: $(BIN) $(PROOF_CHECKER_DIR)/lean.tcalc
	@python3 -B tests/relay/check_shared_tactic.py --binary ./$(BIN) --program $(PROOF_CHECKER_DIR)/lean.tcalc

PROOF_CHECKERS := lean megalodon dedukti hol_light mm0
PROOF_CHECKER_lean := langdef/lean/LeanReduction.module Checking --strategy-from langdef/lean/LeanComputation.module Kernel Answers
PROOF_CHECKER_lean-reconstruct := langdef/lean/LeanReduction.module Reconstruct --strategy-from langdef/lean/LeanComputation.module Kernel Answers
PROOF_CHECKER_megalodon := langdef/megalodon/MegalodonComputation.module Kernel Answers
PROOF_CHECKER_dedukti := langdef/dedukti/DeduktiComputation.module Kernel Answers
# Pattern diagnostics and function eta are separate extensions. The
# default checker continues to use the intensional kernel above.
DEDUKTI_PROFILES := dedukti-patterns dedukti-eta
PROOF_CHECKER_dedukti-patterns := langdef/dedukti/DeduktiProfiles.module Patterns CheckPatterns
PROOF_CHECKER_dedukti-eta := langdef/dedukti/DeduktiProfiles.module Extensional CheckExtensional
PROOF_CHECKER_hol_light := langdef/hol_light/HOLLogic.module HOL --inferences
PROOF_CHECKER_mm0 := langdef/mm0/MM0Logic.module MM0 --inferences

PROOF_CHECKER_PROGRAMS := $(PROOF_CHECKERS:%=$(PROOF_CHECKER_DIR)/%.tcalc)
DEDUKTI_PROFILE_PROGRAMS := $(DEDUKTI_PROFILES:%=$(PROOF_CHECKER_DIR)/%.tcalc)
PROOF_CHECKER_COMPILER := tools/compile_module.metta $(GSLT_COMPILER_INPUTS)

# A module imports only modules of its own directory.
define proof_checker_rule
$(PROOF_CHECKER_DIR)/$(1).tcalc: $(wildcard $(dir $(firstword $(PROOF_CHECKER_$(1))))*.module) $(PROOF_CHECKER_COMPILER) $(BIN)
	@mkdir -p $(PROOF_CHECKER_DIR)
	$(abspath $(BIN)) --no-results --lang petta tools/compile_module.metta $$@.part $(PROOF_CHECKER_$(1))
	@mv $$@.part $$@
endef
$(foreach name,$(PROOF_CHECKERS) $(DEDUKTI_PROFILES) lean-reconstruct,$(eval $(call proof_checker_rule,$(name))))

# The grammar of the files that a program checks: its module in langdef, the theory, and the category of a text. Beside
# the program there is the grammar as a program of the calculus, NAME.reader, and as a parser, NAME.parser. The option
# --reader of the commands chooses one of them. A session that does not find it there, made from this grammar, compiles
# the grammar.
PROOF_CHECKER_GRAMMARS := lean megalodon dedukti hol_light mm0
PROOF_CHECKER_GRAMMAR_lean := json/JsonSyntax.module Texts JsonValue
PROOF_CHECKER_GRAMMAR_megalodon := megalodon/MgSyntax.module Records MgRecord
PROOF_CHECKER_GRAMMAR_dedukti := dedukti/DkSyntax.module Syntax DkFile
PROOF_CHECKER_GRAMMAR_hol_light := hol_light/HolSyntax.module Records HolRecord
PROOF_CHECKER_GRAMMAR_mm0 := mm0/MmuSyntax.module Library MmuFile
PROOF_CHECKER_PARSERS := $(foreach name,$(PROOF_CHECKER_GRAMMARS),$(PROOF_CHECKER_DIR)/$(name).parser $(PROOF_CHECKER_DIR)/$(name).reader)
define proof_checker_parser_rule
$(PROOF_CHECKER_DIR)/$(1).$(2): langdef/$(firstword $(PROOF_CHECKER_GRAMMAR_$(1))) tools/compile_grammar.metta \
		lib/checker_session.metta lib/lib_module.metta $(PROOF_CHECKER_COMPILER) $(BIN)
	@mkdir -p $(PROOF_CHECKER_DIR)
	$(abspath $(BIN)) --no-results --lang petta tools/compile_grammar.metta --reader $(3) $$@.part $(PROOF_CHECKER_GRAMMAR_$(1))
	@mv $$@.part $$@
endef
$(foreach name,$(PROOF_CHECKER_GRAMMARS),$(eval $(call proof_checker_parser_rule,$(name),parser,parser)))
$(foreach name,$(PROOF_CHECKER_GRAMMARS),$(eval $(call proof_checker_parser_rule,$(name),reader,transform)))

.PHONY: proof-checkers test-proof-checkers test-proof-checker-modules test-proof-checker-session test-proof-checker-reading \
	test-proof-checker-texts
proof-checkers: $(PROOF_CHECKER_PROGRAMS) $(PROOF_CHECKER_PARSERS) $(DEDUKTI_PROFILE_PROGRAMS)
.PHONY: dedukti-profiles
dedukti-profiles: $(PROOF_CHECKER_DIR)/dedukti.tcalc $(DEDUKTI_PROFILE_PROGRAMS) \
	$(PROOF_CHECKER_DIR)/dedukti.reader $(PROOF_CHECKER_DIR)/dedukti.parser
test-all: test-proof-checkers test-proof-checker-session test-proof-checker-reading test-proof-checker-texts
test-proof-checkers: $(PROOF_CHECKER_PROGRAMS)
	@sh tests/proof_checkers/run.sh "$(abspath $(BIN))" $(PROOF_CHECKER_DIR) $(PROOF_CHECKERS)

# What the commands share that check files.
test-proof-checker-session: $(PROOF_CHECKER_PARSERS)
	@out=$$("$(abspath $(BIN))" --no-results --lang petta tests/proof_checkers/session.metta \
		"$(abspath $(PROOF_CHECKER_DIR))") || { printf '%s\n' "$$out" | grep '^is ' | tail -n 5; exit 1; }; \
	echo "PASS: $$(printf '%s\n' "$$out" | grep -c '^is ') tests of what the proof checkers share"

test-proof-checker-reading: $(PROOF_CHECKER_PARSERS)
	@set -eu; for reader in parser transform; do \
		out=$$("$(abspath $(BIN))" --no-results --lang petta tests/proof_checkers/reading.metta \
			"$(abspath $(PROOF_CHECKER_DIR))" $$reader) || { printf '%s\n' "$$out" | grep '^is ' | tail -n 5; exit 1; }; \
		echo "PASS: $$(printf '%s\n' "$$out" | grep -c '^is ') tests of how texts are read ($$reader)"; \
	done

# A grammar as a program of the calculus (lib/tcalc_gslt_texts.metta) derives the trees that the parser of the grammar has.
test-proof-checker-texts: $(BIN)
	@out=$$("$(abspath $(BIN))" --no-results --lang petta tests/proof_checkers/texts.metta) || \
		{ printf '%s\n' "$$out" | grep '^is ' | tail -n 5; exit 1; }; \
	echo "PASS: $$(printf '%s\n' "$$out" | grep -c '^is ') tests of grammars as programs"

# The grammars of the files that are checked belong to the readers.
PROOF_CHECKER_MODULES := $(filter-out %Syntax.module,$(wildcard \
	$(foreach name,$(PROOF_CHECKERS),$(dir $(firstword $(PROOF_CHECKER_$(name))))*.module)))
# Both Relay proof profiles come from this one authored definition.
PROOF_CHECKER_MODULES += langdef/relay/Dependent.module
test-proof-checker-modules:
	@from="$(METTAPEDIA_LEAN_CHECKOUT)/../../metta/gslt/module"; \
	test -d "$$from" || { echo 'Set METTAPEDIA_LEAN_ROOT to the MeTTapedia Lean project' >&2; exit 2; }; \
	for module in $(PROOF_CHECKER_MODULES); do cmp "$$from/$${module##*/}" "$$module" || exit 1; done; \
	echo "PASS: $(words $(PROOF_CHECKER_MODULES)) modules are those of MeTTapedia"

# Files of a language, checked by its program from the file to the verdict, and the command that does this. The tests of
# the language NAME are the programs in tests/NAME/computed_kernel:
#
#   make test-NAME-computed-kernel
PROOF_FILE_TESTS := $(sort $(patsubst tests/%/computed_kernel/,%,$(dir $(wildcard tests/*/computed_kernel/*_computed_kernel.metta))))
define proof_file_test
.PHONY: test-$(1)-computed-kernel
test-all: test-$(1)-computed-kernel
test-$(1)-computed-kernel: $(PROOF_CHECKER_DIR)/$(1).tcalc $(filter %/$(1).parser %/$(1).reader,$(PROOF_CHECKER_PARSERS))
	@set -eu; cd tests/$(1)/computed_kernel; for part in *_computed_kernel.metta check_*.metta; do \
		out=$$$$("$(abspath $(BIN))" --no-results --lang petta $$$$part \
			"$(abspath $(PROOF_CHECKER_DIR))/$(1).tcalc" "$(abspath $(BIN))") || \
			{ printf '%s\n' "$$$$out" | grep '^is ' | tail -n 5; exit 1; }; \
		echo "PASS $$$${part%.metta}: $$$$(printf '%s\n' "$$$$out" | grep -c '^is ') tests"; \
	done
endef
$(foreach name,$(PROOF_FILE_TESTS),$(eval $(call proof_file_test,$(name))))
test-lean-computed-kernel: | $(LEAN_BUILD_DIR)

# The same files once more, for the languages with a grammar, where a program of the calculus reads them:
#
#   make test-NAME-read-by-transform
#
# The files of Lean are JSON texts. test-lean-computed-kernel has a few of them read in each way, and
# test-hol_light-computed-kernel has all lines of its records read in each way.
define read_by_transform_test
.PHONY: test-$(1)-read-by-transform
test-all: test-$(1)-read-by-transform
test-$(1)-read-by-transform: $(PROOF_CHECKER_DIR)/$(1).tcalc $(PROOF_CHECKER_DIR)/$(1).reader
	@set -eu; cd tests/$(1)/computed_kernel; for part in *_computed_kernel.metta; do \
		out=$$$$("$(abspath $(BIN))" --no-results --lang petta ../../proof_checkers/read_by_transform.metta $$$$part \
			"$(abspath $(PROOF_CHECKER_DIR))/$(1).tcalc" "$(abspath $(BIN))") || \
			{ printf '%s\n' "$$$$out" | grep '^is ' | tail -n 5; exit 1; }; \
		echo "PASS $$$${part%.metta}: $$$$(printf '%s\n' "$$$$out" | grep -c '^is ') tests with files read by Transform"; \
	done
endef
$(foreach name,$(filter-out lean hol_light,$(PROOF_CHECKER_GRAMMARS)),$(eval $(call read_by_transform_test,$(name))))

# These controls require both the native checker and the derived one.
# Check the verdict, refusal site and assumptions through both readers.
.PHONY: test-lean-kernel-controls test-lean-arena-report test-lean-projected-controls
test-all: test-lean-kernel-controls test-lean-arena-report test-lean-projected-controls
test-lean-projected-controls: $(PROOF_CHECKER_DIR)/lean.tcalc $(PROOF_CHECKER_DIR)/lean-reconstruct.tcalc $(BIN)
	@python3 -B tests/lean/test_neutral_and_prop_args.py "$(abspath $(BIN))" --gslt "$<" \
		--reconstruct "$(PROOF_CHECKER_DIR)/lean-reconstruct.tcalc"

test-lean-arena-report: $(BIN) | $(LEAN_BUILD_DIR)
	@set -eu; tmp=$$(mktemp -d "$(abspath $(LEAN_BUILD_DIR))/report.XXXXXX"); \
	trap 'rm -rf -- "$$tmp"' EXIT; \
	"$(abspath $(BIN))" --no-results --lang petta tests/lean/arena_report.metta "$(abspath $(BIN))" "$$tmp"

test-lean-kernel-controls: $(PROOF_CHECKER_DIR)/lean.tcalc $(PROOF_CHECKER_DIR)/lean.reader $(BIN)
	@set -eu; cd tests/lean/kernel_controls; \
	out=$$("$(abspath $(BIN))" --no-results --lang petta kernel_controls.metta \
		"$(abspath $(PROOF_CHECKER_DIR))/lean.tcalc" "$(abspath $(BIN))") || \
		{ printf '%s\n' "$$out" | tail -n 8; exit 1; }; \
	test "$$(printf '%s\n' "$$out" | grep -c '^is ')" = 12 || \
		{ printf '%s\n' "$$out" | tail -n 8; exit 1; }; \
	echo 'PASS: 24 Lean kernel controls on native and both computed readers'

# Additional comparison with the independently built arenaMM0 executable.
# The stock mm0-c verifier must be on PATH.
.PHONY: test-lean-kernel-controls-mm0
test-lean-kernel-controls-mm0: $(BIN)
	@set -eu; cd tests/lean/kernel_controls; \
	work=$$(mktemp -d); trap 'rm -rf -- "$$work"' EXIT; \
	out=$$("$(abspath $(BIN))" --no-results --lang petta check_mm0.metta \
		"$(abspath $(METTAPEDIA_LEAN_CHECKOUT))/.lake/build/bin/arenaMM0" \
		"$(abspath $(METTAPEDIA_LEAN_CHECKOUT)/../../metta/mm0/lean/natops_base.mmb)" "$$work") || \
		{ printf '%s\n' "$$out" | tail -n 8; exit 1; }; \
	test "$$(printf '%s\n' "$$out" | grep -c '^is ')" = 1 || \
		{ printf '%s\n' "$$out" | tail -n 8; exit 1; }; \
	echo 'PASS: MM0 verdicts match all 24 recorded controls, including explicit declines'

# The same single-bit changes in the inductive block reader and in an
# independently replayed proof file. A native comparison is optional.
.PHONY: test-lean-recursion-flags
test-all: test-lean-recursion-flags
test-lean-recursion-flags: $(PROOF_CHECKER_DIR)/lean.tcalc
	@python3 -B tests/lean/check_recursion_flags.py "$(abspath $(BIN))" "$<"

# What the kernel of Lean costs does not grow with the digits of the numbers in a file.
.PHONY: test-lean-number-growth
test-all: test-lean-number-growth
test-lean-number-growth: $(PROOF_CHECKER_DIR)/lean.tcalc
	@python3 -B tests/lean/computed_kernel/check_number_growth.py "$(abspath $(BIN))" $(PROOF_CHECKER_DIR)/lean.tcalc

.PHONY: test-dedukti-profiles
test-all: test-dedukti-profiles
test-dedukti-profiles: dedukti-profiles
	@python3 -B tests/dedukti/check_profiles.py "$(abspath $(BIN))" "$(abspath $(PROOF_CHECKER_DIR))"
	@python3 -B tests/dedukti/check_reductions.py "$(abspath $(BIN))" "$(abspath $(PROOF_CHECKER_DIR))/dedukti.tcalc"

# Dedukti's kernel and the checkers that are computed from the definition, on small theories.
.PHONY: test-dedukti-kernel
test-all: test-dedukti-kernel
test-dedukti-kernel: cetta-proofs dedukti-profiles
	@python3 -B tests/dedukti/check_kernel.py "$(abspath cetta-proofs)" "$(abspath $(BIN))" "$(abspath $(PROOF_CHECKER_DIR))"
	@python3 -B tests/dedukti/check_random_systems.py "$(abspath cetta-proofs)"

.PHONY: test-dedukti-comparison
test-all: test-dedukti-comparison
test-dedukti-comparison:
	@python3 -B tests/dedukti/test_compare_dk.py

# The reader of Dedukti's files is there in HE, too.
.PHONY: test-dedukti-source
test-all: test-dedukti-source
test-dedukti-source: $(BIN)
	@for language in he petta; do \
		$(abspath $(BIN)) --quiet --lang $$language tests/dedukti/source.metta | \
			diff tests/dedukti/source.$$language.expected - || exit 1; \
	done; echo "PASS: Dedukti's reader in HE and in PeTTa"

# The memory to read a file of Dedukti grows with the file.
.PHONY: test-dedukti-reader-growth
test-all: test-dedukti-reader-growth
test-dedukti-reader-growth: $(BIN)
	@python3 -B tests/dedukti/check_reader_growth.py "$(abspath $(BIN))"

# A Prolog program finds theorems. The kernels of HOL Light, Dedukti and Lean judge its proofs in the same process.
.PHONY: test-prolog-theorems
test-all: test-prolog-theorems
test-prolog-theorems: $(foreach name,dedukti lean,$(PROOF_CHECKER_DIR)/$(name).tcalc $(PROOF_CHECKER_DIR)/$(name).reader)
	@out=$$("$(abspath $(BIN))" --no-results --lang petta tests/prolog/theorems.metta) || \
		{ printf '%s\n' "$$out" | grep '^is ' | tail -n 5; exit 1; }; \
	echo "PASS: $$(printf '%s\n' "$$out" | grep -c '^is ') tests of a Prolog program's theorems before three kernels"

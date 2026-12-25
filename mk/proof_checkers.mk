# The programs that check proofs, compiled from the modules that define five logics (langdef). A program is the text
# of a module, compiled to the Transform calculus. Questions are appended to it, or a session loads it.
#
#   make proof-checkers               all programs, in runtime/checkers, and the parsers of the files that they check
#   make test-proof-checkers          a right and a wrong question to each of them
#   make test-proof-checker-session   what the commands share that check files
#   make test-proof-checker-modules   the modules are those of MeTTapedia, where theorems are proved about them;
#                                     needs METTAPEDIA_LEAN_ROOT
#
# The table names a program, its module and theory, and the Strategy block by which the module computes its judgments.
# Without a strategy the program holds the inferences as they are written, and derivations are given to it.
PROOF_CHECKER_DIR ?= runtime/checkers
PROOF_CHECKERS := lean megalodon dedukti hol_light mm0
PROOF_CHECKER_lean := langdef/lean/LeanComputation.module Kernel Answers
PROOF_CHECKER_megalodon := langdef/megalodon/MegalodonComputation.module Kernel Answers
PROOF_CHECKER_dedukti := langdef/dedukti/DeduktiComputation.module Kernel Answers
PROOF_CHECKER_hol_light := langdef/hol_light/HOLLogic.module HOL
PROOF_CHECKER_mm0 := langdef/mm0/MM0Logic.module MM0

PROOF_CHECKER_PROGRAMS := $(PROOF_CHECKERS:%=$(PROOF_CHECKER_DIR)/%.tcalc)
PROOF_CHECKER_COMPILER := tools/compile_module.metta lib/lib_ast.metta langdef/parsers/module_v1.cf \
	$(wildcard lib/tcalc_gslt*.metta lib/gslt/*/*.metta lib/gslt/*/*/*.metta)

# A module imports only modules of its own directory.
define proof_checker_rule
$(PROOF_CHECKER_DIR)/$(1).tcalc: $(wildcard $(dir $(firstword $(PROOF_CHECKER_$(1))))*.module) $(PROOF_CHECKER_COMPILER) $(BIN)
	@mkdir -p $(PROOF_CHECKER_DIR)
	$(abspath $(BIN)) --no-results --lang petta tools/compile_module.metta $$@.part $(PROOF_CHECKER_$(1))
	@mv $$@.part $$@
endef
$(foreach name,$(PROOF_CHECKERS),$(eval $(call proof_checker_rule,$(name))))

# The grammar of the files that a program checks: its module in langdef, the theory, and the category of a text. Its
# parser is stored beside the program. A session that finds no parser of this grammar there compiles the grammar.
PROOF_CHECKER_GRAMMARS := megalodon dedukti mm0
PROOF_CHECKER_GRAMMAR_megalodon := megalodon/MgSyntax.module Records MgRecord
PROOF_CHECKER_GRAMMAR_dedukti := dedukti/DkSyntax.module Syntax DkFile
PROOF_CHECKER_GRAMMAR_mm0 := mm0/MmuSyntax.module Library MmuFile
PROOF_CHECKER_PARSERS := $(PROOF_CHECKER_GRAMMARS:%=$(PROOF_CHECKER_DIR)/%.parser)
define proof_checker_parser_rule
$(PROOF_CHECKER_DIR)/$(1).parser: langdef/$(firstword $(PROOF_CHECKER_GRAMMAR_$(1))) tools/compile_grammar.metta \
		lib/checker_session.metta lib/lib_module.metta $(BIN)
	@mkdir -p $(PROOF_CHECKER_DIR)
	$(abspath $(BIN)) --no-results --lang petta tools/compile_grammar.metta $$@.part $(PROOF_CHECKER_GRAMMAR_$(1))
	@mv $$@.part $$@
endef
$(foreach name,$(PROOF_CHECKER_GRAMMARS),$(eval $(call proof_checker_parser_rule,$(name))))

.PHONY: proof-checkers test-proof-checkers test-proof-checker-modules test-proof-checker-session
proof-checkers: $(PROOF_CHECKER_PROGRAMS) $(PROOF_CHECKER_PARSERS)
SUITE_CORRECTNESS_GATES += test-proof-checkers test-proof-checker-session
test-proof-checkers: $(PROOF_CHECKER_PROGRAMS)
	@sh tests/proof_checkers/run.sh "$(abspath $(BIN))" $(PROOF_CHECKER_DIR) $(PROOF_CHECKERS)

# What the commands share that check files: the stored parsers and the verdicts.
test-proof-checker-session: $(PROOF_CHECKER_PARSERS)
	@out=$$("$(abspath $(BIN))" --no-results --lang petta tests/proof_checkers/session.metta \
		"$(abspath $(PROOF_CHECKER_DIR))") || { printf '%s\n' "$$out" | grep '^is ' | tail -n 5; exit 1; }; \
	echo "PASS: $$(printf '%s\n' "$$out" | grep -c '^is ') tests of what the proof checkers share"

# The grammars of the files that are checked belong to the readers.
PROOF_CHECKER_MODULES := $(filter-out %Syntax.module,$(wildcard \
	$(foreach name,$(PROOF_CHECKERS),$(dir $(firstword $(PROOF_CHECKER_$(name))))*.module)))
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
SUITE_CORRECTNESS_GATES += test-$(1)-computed-kernel
test-$(1)-computed-kernel: $(PROOF_CHECKER_DIR)/$(1).tcalc $(filter %/$(1).parser,$(PROOF_CHECKER_PARSERS))
	@set -eu; cd tests/$(1)/computed_kernel; for part in *_computed_kernel.metta check_*.metta; do \
		out=$$$$("$(abspath $(BIN))" --no-results --lang petta $$$$part \
			"$(abspath $(PROOF_CHECKER_DIR))/$(1).tcalc" "$(abspath $(BIN))") || \
			{ printf '%s\n' "$$$$out" | grep '^is ' | tail -n 5; exit 1; }; \
		echo "PASS $$$${part%.metta}: $$$$(printf '%s\n' "$$$$out" | grep -c '^is ') tests"; \
	done
endef
$(foreach name,$(PROOF_FILE_TESTS),$(eval $(call proof_file_test,$(name))))
test-lean-computed-kernel: | $(LEAN_BUILD_DIR)

# What the kernel of Lean costs does not grow with the digits of the numbers in a file.
.PHONY: test-lean-number-growth
SUITE_CORRECTNESS_GATES += test-lean-number-growth
test-lean-number-growth: $(PROOF_CHECKER_DIR)/lean.tcalc
	@python3 -B tests/lean/computed_kernel/check_number_growth.py "$(abspath $(BIN))" $(PROOF_CHECKER_DIR)/lean.tcalc

# The memory to read a file of Dedukti grows with the file.
.PHONY: test-dedukti-reader-growth
SUITE_CORRECTNESS_GATES += test-dedukti-reader-growth
test-dedukti-reader-growth: $(BIN)
	@python3 -B tests/dedukti/check_reader_growth.py "$(abspath $(BIN))"

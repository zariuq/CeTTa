# The programs that check proofs, compiled from the modules that define five logics (langdef). A program is the text
# of a module, compiled to the Transform calculus. Questions are appended to it, or a session loads it.
#
#   make proof-checkers               all programs, in runtime/checkers
#   make test-proof-checkers          a right and a wrong question to each of them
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

.PHONY: proof-checkers test-proof-checkers test-proof-checker-modules
proof-checkers: $(PROOF_CHECKER_PROGRAMS)
test-all: test-proof-checkers
test-proof-checkers: $(PROOF_CHECKER_PROGRAMS)
	@sh tests/proof_checkers/run.sh "$(abspath $(BIN))" $(PROOF_CHECKER_DIR) $(PROOF_CHECKERS)

# The grammar of Dedukti's files (DkSyntax) belongs to the reader.
PROOF_CHECKER_MODULES := $(filter-out %/DkSyntax.module,$(wildcard \
	$(foreach name,$(PROOF_CHECKERS),$(dir $(firstword $(PROOF_CHECKER_$(name))))*.module)))
test-proof-checker-modules:
	@from="$(METTAPEDIA_LEAN_CHECKOUT)/../../metta/gslt/module"; \
	test -d "$$from" || { echo 'Set METTAPEDIA_LEAN_ROOT to the MeTTapedia Lean project' >&2; exit 2; }; \
	for module in $(PROOF_CHECKER_MODULES); do cmp "$$from/$${module##*/}" "$$module" || exit 1; done; \
	echo "PASS: $(words $(PROOF_CHECKER_MODULES)) modules are those of MeTTapedia"

# Files of Lean, checked by its program from the file to the verdict, and the command that does this.
.PHONY: test-lean-computed-kernel
test-all: test-lean-computed-kernel
test-lean-computed-kernel: $(PROOF_CHECKER_DIR)/lean.tcalc | $(LEAN_BUILD_DIR)
	@set -eu; for part in lean_computed_kernel check_lean_export; do \
		out=$$(cd tests/lean/computed_kernel && "$(abspath $(BIN))" --no-results --lang petta \
			$$part.metta "$(abspath $(PROOF_CHECKER_DIR))/lean.tcalc" "$(abspath $(BIN))") || \
			{ printf '%s\n' "$$out" | grep '^is ' | tail -n 5; exit 1; }; \
		echo "PASS Lean $$part: $$(printf '%s\n' "$$out" | grep -c '^is ') tests"; \
	done

# Files of Dedukti, checked by its program from the file to the verdict.
.PHONY: test-dedukti-computed-kernel
test-all: test-dedukti-computed-kernel
test-dedukti-computed-kernel: $(PROOF_CHECKER_DIR)/dedukti.tcalc
	@set -eu; out=$$(cd tests/dedukti/computed_kernel && "$(abspath $(BIN))" --no-results --lang petta \
		dedukti_computed_kernel.metta "$(abspath $(PROOF_CHECKER_DIR))/dedukti.tcalc") || \
		{ printf '%s\n' "$$out" | grep '^is ' | tail -n 5; exit 1; }; \
	echo "PASS Dedukti kernel: $$(printf '%s\n' "$$out" | grep -c '^is ') tests"

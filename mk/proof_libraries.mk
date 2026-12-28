# Libraries of other provers, checked again by the programs of mk/proof_checkers.mk, in sessions of the Transform
# calculus (tools/check_megalodon.metta, tools/check_hol_light.metta, tools/check_mm0.metta).
#
#   make test-tcalc-libraries            small ones, right and wrong; test-tcalc runs this
#
# Whole libraries are material outside CeTTa, so make test never checks one. Each target says what it needs:
#
#   make test-tcalc-megalodon-library MEGALODON_DOCUMENT=FILE    what `megalodon -sexprinfo` prints for a document
#   make test-tcalc-mm0-library MM0_LIBRARY=FILE                 an MM0 file with its proofs as text, like
#                                                                examples/peano.mmu of the MM0 repository
#   make test-tcalc-hol-library HOL_LIGHT_ROOT=DIRECTORY         all that a built HOL Light loads when it starts; its
#                                                                inferences are recorded first, which takes minutes,
#                                                                and then written as proofs of its theorems
#   make test-tcalc-hol-library HOL_LIGHT_RECORD=FILE            such a record of theorems with their proofs
#
# These files have up to some hundred megabytes. So they are not read by a program of the calculus.
PROOF_LIBRARIES := tests/tcalc/libraries
CHECK_MEGALODON_LIBRARY = "$(abspath $(BIN))" --no-results --lang petta tools/check_megalodon.metta
CHECK_HOL_LIBRARY = "$(abspath $(BIN))" --no-results --lang petta tools/check_hol_light.metta
CHECK_MM0_LIBRARY = "$(abspath $(BIN))" --no-results --lang petta tools/check_mm0.metta

PROOF_LIBRARY_TESTS := test-tcalc-libraries test-tcalc-hol-proofs test-tcalc-megalodon-library test-tcalc-hol-library test-tcalc-mm0-library
.PHONY: $(PROOF_LIBRARY_TESTS)
test-tcalc-megalodon-library: $(PROOF_CHECKER_DIR)/megalodon.tcalc $(PROOF_CHECKER_DIR)/megalodon.parser
test-tcalc-hol-proofs test-tcalc-hol-library: $(PROOF_CHECKER_DIR)/hol_light.tcalc $(PROOF_CHECKER_DIR)/hol_light.reader
test-tcalc-mm0-library: $(PROOF_CHECKER_DIR)/mm0.tcalc $(PROOF_CHECKER_DIR)/mm0.parser

test-tcalc: test-tcalc-libraries
test-tcalc-libraries: test-megalodon-computed-kernel test-hol_light-computed-kernel test-mm0-computed-kernel test-tcalc-hol-proofs

# The inferences of a small library, written as proofs of its theorems, in one part and in parts of one lemma.
test-tcalc-hol-proofs: | $(TCALC_TEST_DIR)
	@set -eu; for size in 100000 1; do \
		python3 -B $(PROOF_LIBRARIES)/hol_light_proofs.py tests/hol_light/computed_kernel/inferences.txt $(TCALC_TEST_DIR)/hol_light_small.txt $$size; \
		$(CHECK_HOL_LIBRARY) $(PROOF_CHECKER_DIR)/hol_light.tcalc $(TCALC_TEST_DIR)/hol_light_small.txt | grep '(Accepted .*(theorems 17) (axioms ("ETA_AX")) (definitions 4) (type-definitions 4)'; \
	done

test-tcalc-megalodon-library:
	@test -n "$(MEGALODON_DOCUMENT)" || { echo "set MEGALODON_DOCUMENT to what megalodon -sexprinfo prints for a document" >&2; exit 2; }
	$(CHECK_MEGALODON_LIBRARY) --reader parser $(PROOF_CHECKER_DIR)/megalodon.tcalc "$(MEGALODON_DOCUMENT)"

test-tcalc-mm0-library:
	@test -n "$(MM0_LIBRARY)" || { echo "set MM0_LIBRARY to an MM0 file with its proofs as text (.mmu)" >&2; exit 2; }
	$(CHECK_MM0_LIBRARY) --reader parser $(PROOF_CHECKER_DIR)/mm0.tcalc "$(MM0_LIBRARY)"

ifneq ($(strip $(HOL_LIGHT_ROOT)),)
HOL_LIGHT_RECORD ?= $(TCALC_TEST_DIR)/hol_light_record.txt
$(TCALC_TEST_DIR)/hol_light_inferences.txt: $(PROOF_LIBRARIES)/hol_light_record.py $(wildcard $(HOL_LIGHT_ROOT)/*.ml) | $(TCALC_TEST_DIR)
	python3 -B $< "$(HOL_LIGHT_ROOT)" $@.part
	@mv $@.part $@
$(TCALC_TEST_DIR)/hol_light_record.txt: $(PROOF_LIBRARIES)/hol_light_proofs.py $(TCALC_TEST_DIR)/hol_light_inferences.txt
	python3 -B $^ $@.part
	@mv $@.part $@
test-tcalc-hol-library: $(HOL_LIGHT_RECORD)
endif
test-tcalc-hol-library:
	@test -n "$(HOL_LIGHT_RECORD)" || { echo "set HOL_LIGHT_ROOT to a built HOL Light, or HOL_LIGHT_RECORD to a record of one" >&2; exit 2; }
	$(CHECK_HOL_LIBRARY) --reader lines $(PROOF_CHECKER_DIR)/hol_light.tcalc "$(HOL_LIGHT_RECORD)"

# A definition as a MeTTa program (lib/gslt/petta/). Each test is one file with
# one set of answers for both dialects; text, programs, words and he are for PeTTa
# alone.
# test-gslt-petta-programs unfolds every file in tests/petta and compares what it
# prints. test-gslt-basis runs the modules of langdef/basis by their definition
# alone, step by step; a test that finds something wrong prints a line with FAIL.
GSLT_PETTA_TESTS = small lang answers names boundaries steps hol_light mm0 arithmetic lambda rho prepared
GSLT_BASIS_TESTS = $(sort $(wildcard tests/langdef/basis/test_*.metta))

.PHONY: test-gslt-petta
test-gslt-petta: $(BIN)
	@status=0; \
	check() { \
	  said=$$(./$(BIN) --quiet --no-results --lang $$2 --profile extended tests/gslt/petta/$$1.metta 2>&1); ended=$$?; \
	  if [ $$ended -eq 0 ] && printf '%s\n' "$$said" | diff - tests/gslt/petta/$$1.expected; \
	  then echo "PASS: $$1 in $$2"; else echo "FAIL: $$1 in $$2 (exit $$ended)"; return 1; fi; }; \
	pids=; for name in $(GSLT_PETTA_TESTS); do for dialect in petta he; do \
	  check $$name $$dialect & pids="$$pids $$!"; done; done; \
	for name in text programs words he; do check $$name petta & pids="$$pids $$!"; done; \
	for pid in $$pids; do wait $$pid || status=1; done; exit $$status

.PHONY: test-gslt-petta-programs
test-gslt-petta-programs: $(BIN)
	@python3 -B tests/gslt/petta/check_programs.py ./$(BIN) tests/petta

.PHONY: test-gslt-basis
test-gslt-basis: $(BIN)
	@status=0; for file in $(GSLT_BASIS_TESTS); do \
	  said=$$(./$(BIN) --quiet --no-results --lang petta --profile extended $$file 2>&1); ended=$$?; \
	  if [ $$ended -eq 0 ] && ! printf '%s\n' "$$said" | grep -q FAIL; then echo "PASS: $$file"; \
	  else echo "FAIL: $$file (exit $$ended)"; printf '%s\n' "$$said" | grep FAIL | head -5; status=1; fi; \
	done; exit $$status

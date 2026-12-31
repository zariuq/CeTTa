# A definition as a MeTTa program (lib/gslt/petta/). Each test is one file with
# one set of answers for both dialects; text, programs, words, he and searches are
# for PeTTa alone.
# test-gslt-petta-programs unfolds every file in tests/petta and compares what it
# prints. test-gslt-relay translates small programs of PeTTa for Relay and compares both
# runs. test-gslt-basis runs the modules of langdef/basis by their definition
# alone, step by step; a test that finds something wrong prints a line with FAIL.
# test-gslt-registers takes programs over whole numbers and terms through
# langdef/basis/Registers.module, Division.module and Records.module to the processor.
GSLT_PETTA_TESTS = small again lang answers names boundaries steps hol_light mm0 arithmetic lambda rho prepared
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
	for name in text programs words he searches; do check $$name petta & pids="$$pids $$!"; done; \
	for pid in $$pids; do wait $$pid || status=1; done; exit $$status

.PHONY: test-gslt-petta-programs
test-gslt-petta-programs: $(BIN)
	@python3 -B tests/gslt/petta/check_programs.py ./$(BIN) tests/petta

# Spaces as modules: what their atoms mean, beside a model that works it out in another way.
.PHONY: test-gslt-live
test-gslt-live: $(BIN)
	@status=0; check() { \
	  said=$$(./$(BIN) --quiet --no-results --lang $$2 --profile extended tests/gslt/live/$$1.metta 2>&1); ended=$$?; \
	  if [ $$ended -eq 0 ] && printf '%s\n' "$$said" | diff - tests/gslt/live/$$1.expected; \
	  then echo "PASS: $$1 in $$2"; else echo "FAIL: $$1 in $$2 (exit $$ended)"; return 1; fi; }; \
	pids=; for name in both_ways answers changes; do for dialect in petta he; do \
	  check $$name $$dialect & pids="$$pids $$!"; done; done; \
	check language petta & pids="$$pids $$!"; \
	for pid in $$pids; do wait $$pid || status=1; done; \
	for form in "" "--dialect he" "--language"; do \
	  python3 -B tests/gslt/live/check_spaces.py ./$(BIN) $$form --spaces 2 --questions 8 || status=1; done; exit $$status

.PHONY: test-gslt-relay
test-gslt-relay: $(BIN)
	@python3 -B tests/gslt/petta/check_relay.py ./$(BIN) tests/gslt/petta/relay
	@python3 -B tests/gslt/petta/check_definitions.py ./$(BIN)

.PHONY: test-gslt-basis
test-gslt-basis: $(BIN)
	@status=0; for file in $(GSLT_BASIS_TESTS); do \
	  said=$$(./$(BIN) --quiet --no-results --lang petta --profile extended $$file 2>&1); ended=$$?; \
	  if [ $$ended -eq 0 ] && ! printf '%s\n' "$$said" | grep -q FAIL; then echo "PASS: $$file"; \
	  else echo "FAIL: $$file (exit $$ended)"; printf '%s\n' "$$said" | grep FAIL | head -5; status=1; fi; \
	done; exit $$status

.PHONY: test-gslt-registers
test-gslt-registers: $(BIN) runtime/words/lower-words $(TISA_RUNNER)
	@python3 -B tests/gslt/petta/check_registers.py ./$(BIN) $(filter-out $(BIN),$^)
	@python3 -B tests/gslt/petta/check_records.py ./$(BIN)
	@./$(BIN) --quiet --no-results --lang petta --profile extended tests/gslt/petta/registers.metta | diff tests/gslt/petta/registers.expected -
	@echo 'PASS: what a function is does not change on the processor'

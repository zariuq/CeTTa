# Compile the independent Transform receiver. The public Relay checker keeps
# its own image and can be loaded in the same world by the caller.
.PHONY: relay-transform-checkers test-relay-transform-checkers
SUITE_CORRECTNESS_GATES += test-relay-transform-checkers

RELAY_TRANSFORM_IMAGE := lib/relay_transform_checkers.metta
RELAY_TRANSFORM_COMPILE = $(CETTA_BIN_INVOKE) --lang petta --profile extended --no-results tools/compile_relay_checkers.metta

relay-transform-checkers: $(BIN)
	@set -eu; out=$$(mktemp "$(RELAY_TRANSFORM_IMAGE).XXXXXX"); \
	trap 'rm -f -- "$$out"' EXIT; \
	$(RELAY_TRANSFORM_COMPILE) --out "$$out"; \
	test -s "$$out"; chmod u=rw,g=r,o= "$$out"; \
	mv -f -- "$$out" "$(RELAY_TRANSFORM_IMAGE)"

test-relay-transform-checkers: $(BIN)
	@set -eu -o pipefail; out=$$(mktemp); \
	trap 'rm -f -- "$$out"' EXIT; \
	$(RELAY_TRANSFORM_COMPILE) --out "$$out"; \
	cmp "$(RELAY_TRANSFORM_IMAGE)" "$$out"; \
	$(CETTA_BIN_INVOKE) --quiet --lang relay tests/relay/transform_checkers.metta \
	  | diff -u tests/relay/transform_checkers.expected -; \
	echo 'PASS: Relay and Transform proof receivers, inference and replay'

# Replay the shared witnesses in a separate process. Decode a data record
# with the receiver's reader and keep printed terms out of executable syntax.
.PHONY: test-relay-transform-replay test-relay-guest-readers
RELAY_READER_DIR := tests/relay/readers
RELAY_READER = $(CETTA_BIN_INVOKE) --quiet --lang relay

test-relay-transform-replay: $(BIN)
	@set -eu -o pipefail; d=$$(mktemp -d); \
	trap 'rm -f -- "$$d/raw" "$$d/data"; rmdir "$$d"' EXIT; \
	$(RELAY_READER) $(RELAY_READER_DIR)/issue.metta > "$$d/raw"; \
	test "$$(wc -l < "$$d/raw")" -eq 1; \
	sed -n 's/^\[\((Witnesses .*)\)\]$$/\1/p' "$$d/raw" > "$$d/data"; \
	test -s "$$d/data"; \
	$(RELAY_READER) --relay-text source "$$d/data" $(RELAY_READER_DIR)/receive.metta \
	  | diff -u $(RELAY_READER_DIR)/receive.expected -; \
	echo 'PASS: cross-process replay, binders and changed Transform conclusion'

test-relay-guest-readers: $(BIN)
	@set -eu -o pipefail; d=$$(mktemp -d); \
	trap 'rm -f -- "$$d"/{he,petta}.{fields,images,law,step,rule}; rmdir "$$d"' EXIT; \
	$(RELAY_READER) --relay-text source examples/relay/RelayWorkshop.module \
	  $(RELAY_READER_DIR)/guest.metta | diff -u $(RELAY_READER_DIR)/guest.expected -; \
	for host in petta he; do \
	  $(CETTA_BIN_INVOKE) --lang $$host --profile extended --no-results \
	    $(RELAY_READER_DIR)/declarations.metta --mutate "$$d/$$host" > "$$d/$$host.fields"; \
	  $(CETTA_BIN_INVOKE) --lang $$host --profile extended --no-results \
	    $(RELAY_READER_DIR)/images.metta > "$$d/$$host.images"; \
	done; \
	cmp "$$d/petta.fields" "$$d/he.fields"; cmp "$$d/petta.images" "$$d/he.images"; \
	f="$$d/petta.fields"; g="$$d/petta.images"; \
	head -8 "$$f" | diff -u $(RELAY_READER_DIR)/fields.expected -; \
	test "$$(wc -l < "$$f")" -eq 12; \
	sed -n '9p' "$$f" | grep -q '^[(]Rows 3 1 .*[(]law-site .*[(]step-site .*[(]rule-site Done .*[(]rule-site Next '; \
	test "$$(sed -n '10p' "$$f" | grep -o '[(]Token ' | wc -l)" -eq 2; \
	test "$$(sed -n '10p' "$$f" | grep -o '[(]dfa ' | wc -l)" -eq 2; \
	sed -n '11p' "$$f" | grep -Fq '(congruence \"proof:Applied\" 0 (Pi \"Nat\" (i. (\"Tag\" i))) (body \"Nat\"))'; \
	tail -1 "$$f" | grep -Fxq '(Sites changed changed changed)'; \
	test "$$(wc -l < "$$g")" -eq 9; \
	test "$$(grep -Ec '^\(Image [1-9][0-9]* [0-9]+ "[[:xdigit:]]{64}"\)$$' "$$g")" -eq 9; \
	test "$$(tail -2 "$$g" | sort -u | wc -l)" -eq 1; \
	echo 'PASS: guest readers, rule changes, proof layouts and compiler images'

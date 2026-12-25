# Checked execution (src/checked.h): the registry of route pairs, their modes, observation
# points, causes left uncovered and observation schemas, declared in lib/checked_routes.data and
# exported by src/checked_routes.export to src/generated/checked_routes.generated.h.  The header
# is checked in, so building needs no Cesta tool; regenerating it, and checking that the
# checked-in header is what the declaration generates, uses it.
.PHONY: checked-routes-regenerate check-checked-routes-generated
checked-routes-regenerate: $(CESTA)
	@set -eu; $(CESTA) tables check lib/checked_routes.data > /dev/null; \
	(cd src && $(CESTA) export-header checked_routes.export -o generated/checked_routes.generated.h); \
	echo "wrote src/generated/checked_routes.generated.h"
check-checked-routes-generated: $(CESTA)
	@set -eu; work=$$(mktemp -d $(CURDIR)/runtime/checked-routes.XXXXXX); trap 'rm -rf "$$work"' EXIT; \
	$(CESTA) tables check lib/checked_routes.data > /dev/null; \
	(cd src && $(CESTA) export-header checked_routes.export -o "$$work/checked_routes.generated.h"); \
	cmp -s "$$work/checked_routes.generated.h" src/generated/checked_routes.generated.h || \
		{ echo "FAIL: src/generated/checked_routes.generated.h is not what src/checked_routes.export generates"; exit 1; }; \
	echo "PASS: lib/checked_routes.data checks and its header regenerates byte for byte"

# The switch as the runtime reads it: the entries, the settings accepted and refused, sampling, the
# counts and the report, and a refused CETTA_CHECK stopping a program before main.  Compiled with
# the warnings of the strictest program that links it (the tcalc lane's).  In a build with
# CETTA_CHECKED_EXECUTION_OFF=1, the switch compiled out: every entry as built, and a CETTA_CHECK
# that would make one active stopping a program before main.
CHECKED_REGISTRY_TEST_BIN = runtime/test_checked_registry-$(BUILD_OBJ_TAG)
$(CHECKED_REGISTRY_TEST_BIN): tests/support/test_checked_registry.c $(CHECKED_DEPS) $(BUILD_CONFIG_HEADER)
	@mkdir -p $(dir $@)
	$(CC) $(CPPFLAGS) $(CFLAGS) -Wextra -Wpedantic -Wshadow -Wconversion -Wno-sign-conversion \
		-o $@ $< $(CHECKED_SRC)
.PHONY: test-checked-registry
ifeq ($(CETTA_CHECKED_EXECUTION_OFF),1)
test-checked-registry: $(CHECKED_REGISTRY_TEST_BIN)
	@set -eu; out=$$(mktemp $(CURDIR)/runtime/checked-off.XXXXXX); trap 'rm -f "$$out"' EXIT; \
	env -u CETTA_CHECK -u CETTA_CHECK_REPORT ./$(CHECKED_REGISTRY_TEST_BIN); \
	status=0; env -u CETTA_CHECK_REPORT CETTA_CHECK=tcalc.shortcuts=checked ./$(CHECKED_REGISTRY_TEST_BIN) \
		> "$$out" 2>&1 || status=$$?; \
	test "$$status" = 2 && \
		grep -qx "CETTA_CHECK: checked execution is compiled out of this build (CETTA_CHECKED_EXECUTION_OFF): tcalc.shortcuts runs as built" "$$out" || \
		{ echo "FAIL: compiled out, a CETTA_CHECK naming an entry must stop the program before main (status $$status)"; \
		  cat "$$out"; exit 1; }; \
	echo "PASS: compiled out, a CETTA_CHECK naming an entry stops the program before main"
else
test-checked-registry: $(CHECKED_REGISTRY_TEST_BIN)
	@set -eu; report=$$(mktemp $(CURDIR)/runtime/checked-report.XXXXXX); trap 'rm -f "$$report" "$$report.out"' EXIT; \
	env -u CETTA_CHECK -u CETTA_CHECK_REPORT ./$(CHECKED_REGISTRY_TEST_BIN); \
	env -u CETTA_CHECK_REPORT CETTA_CHECK=checked ./$(CHECKED_REGISTRY_TEST_BIN) started-checked; \
	rm -f "$$report"; env -u CETTA_CHECK ./$(CHECKED_REGISTRY_TEST_BIN) report "$$report"; \
	status=0; env -u CETTA_CHECK_REPORT CETTA_CHECK=tcalc.shortcuts=diff ./$(CHECKED_REGISTRY_TEST_BIN) \
		> "$$report.out" 2>&1 || status=$$?; \
	test "$$status" = 2 && \
		grep -qx "CETTA_CHECK: unknown mode 'diff' (modes: fast, reference, checked, sampled:N)" "$$report.out" || \
		{ echo "FAIL: a refused CETTA_CHECK must stop the program before main (status $$status)"; \
		  cat "$$report.out"; exit 1; }; \
	echo "PASS: a refused CETTA_CHECK stops the program before main, naming the modes there are"
endif

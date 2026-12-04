# The HOL Light kernel module compiled by rulec (tools/rulec), run by CeTTa as the native module
# "holmodule".  generated/ is written by tools/rulec/regen_hol_light_module.sh from the module's
# core rows and validated there (decision DAGs and the generated dispatch code against the rules).
# Names, types and terms are interned nodes, id tables arrays; the judgments of hol.bindings are
# answered by the generic components of native/rule_components.  Streams are read by the HOLR reader
# compiled from its GSLT modules (native/holr_reader_module) and fed to the module while it runs
# (native/rule_module/rc_feed.c, described by hlm_feed.c); of native/hol_light only the stream
# format's constants (opcodes, flags, policies) are used.  hlm_instance.c is the module's instance of
# the rule runtime, the components, the feed and the generic host glue (native/rule_module/
# rcm_cetta.c): one translation unit with the instance's own global names (as every compiled module).
# generated/'s rulec outputs, from the kernel's core rows (generated/HOLLightKernel.wire)
HOL_GEN = native/hol_light_module/generated
HOL_RULEC_OUTPUTS = $(HOL_GEN)/hol_module.c $(HOL_GEN)/hol_module_ids.h $(HOL_GEN)/HOLLightKernel.dag $(HOL_GEN)/census.txt
$(HOL_RULEC_OUTPUTS) &: $(HOL_GEN)/HOLLightKernel.wire native/hol_light_module/hol.bindings $(RULEC_TRACKED_DEPS) | $(RULEC_BIN) $(RULEC_VALIDATE_BIN)
	$(call rulec_tracked_module,$(HOL_GEN),HOLLightKernel,hol_module.c,hol_module_ids.h,--functional \
		--layers data=not-yes$(comma)syntax=bool-ty$(comma)kernel=type-of-var$(comma)rules=REFL$(comma)theory=initial-theory$(comma)replay=policy-max-open \
		--safepoint hl:run --cache-constants --bindings native/hol_light_module/hol.bindings)
$(HOL_GEN)/hol_instance_names.h: $(HOL_RULEC_OUTPUTS) native/hol_light_module/hlm_instance.c native/hol_light_module/hlm_feed.c \
		native/hol_light_module/holm_cetta_module.h $(wildcard native/hol_light/*.[ch]) $(RULEC_INSTANCE_DEPS)
	$(call rulec_instance_names,native/hol_light_module/hlm_instance.c,hlm_,cetta_holm_dispatch)
SRC += native/hol_light_module/hlm_instance.c

# The module on fixture streams (tests/rulec/holmodule/check.metta): accepted, refused by the kernel,
# and malformed (a wrong checksum, cut inside a record, a wrong magic number, a byte after the end).
# The rule compiler's own client gate: the lambda calculus compiled with and without its bindings.
.PHONY: test-holmodule test-rulec-lambda
test-holmodule: $(BIN) tests/rulec/holmodule/check.metta tests/rulec/holmodule/check.expected \
	tests/rulec/holmodule/measure.metta tests/rulec/holmodule/measure.he.expected tests/rulec/holmodule/measure.petta.expected
	@mkdir -p runtime
	@$(call cetta_exec,./$(BIN)) --lang he tests/rulec/holmodule/check.metta > runtime/test-holmodule.out 2>&1
	@diff -u tests/rulec/holmodule/check.expected runtime/test-holmodule.out
	@$(call cetta_exec,./$(BIN)) --lang he tests/rulec/holmodule/measure.metta 2>&1 \
		| sed -E 's/(\(holm:measure [0-9]+) [0-9]+ [0-9]+ /\1 <ns> <ns> /' > runtime/test-holmodule-measure.he.out
	@diff -u tests/rulec/holmodule/measure.he.expected runtime/test-holmodule-measure.he.out
	@$(call cetta_exec,./$(BIN)) --lang petta tests/rulec/holmodule/measure.metta 2>&1 \
		| sed -E 's/(\(holm:measure [0-9]+) [0-9]+ [0-9]+ /\1 <ns> <ns> /' > runtime/test-holmodule-measure.petta.out
	@diff -u tests/rulec/holmodule/measure.petta.expected runtime/test-holmodule-measure.petta.out
	@echo "PASS: holmodule reads every fixture stream through the compiled HOLR reader and gives the kernel's verdicts, measurements (HE + PeTTa), refusals and malformations"
test-rulec-lambda: $(BIN)
	@sh tests/rulec/lambda/gate.sh ./$(BIN)
# Values held unboxed meet every kind of collection point (tests/rulec/unboxgc): the fields of every one live
# across a collection are among its roots, checked under AddressSanitizer with collections at nearly every
# tail call.
.PHONY: test-rulec-unboxed-collection
test-rulec-unboxed-collection: $(BIN)
	@sh tests/rulec/unboxgc/gate.sh ./$(BIN)
# the instance's objects are compiled after its generated files
$(foreach variant,o stage0.o runtime-stats.o,native/hol_light_module/hlm_instance.$(BUILD_OBJ_TAG).$(variant)): $(HOL_GEN)/hol_instance_names.h $(HOL_RULEC_OUTPUTS)

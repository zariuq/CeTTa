# The Megalodon kernel module compiled by rulec (tools/rulec), run by CeTTa as the native module
# "mgmodule" (lib/mgmodule.metta).  generated/ is written by tools/rulec/regen_megalodon_module.sh
# from the module's core rows and validated there.  mgm_instance.c is the module's instance of the
# rule runtime, the components and the generic host glue (native/rule_module/rcm_cetta.c): one
# translation unit with the instance's own global names (as every compiled module).
# generated/'s rulec outputs, from the kernel's core rows (generated/MegalodonKernel.wire)
MGK_GEN = native/megalodon_module/generated
MGK_RULEC_OUTPUTS = $(MGK_GEN)/mgk_module.c $(MGK_GEN)/mgk_module_ids.h $(MGK_GEN)/MegalodonKernel.dag $(MGK_GEN)/census.txt
$(MGK_RULEC_OUTPUTS) &: $(MGK_GEN)/MegalodonKernel.wire native/megalodon_module/mgk.bindings $(RULEC_TRACKED_DEPS) | $(RULEC_BIN) $(RULEC_VALIDATE_BIN)
	$(call rulec_tracked_module,$(MGK_GEN),MegalodonKernel,mgk_module.c,mgk_module_ids.h,--functional --bindings native/megalodon_module/mgk.bindings)
$(MGK_GEN)/mgk_instance_names.h: $(MGK_RULEC_OUTPUTS) native/megalodon_module/mgm_instance.c native/megalodon_module/mgm_instance.h $(RULEC_INSTANCE_DEPS)
	$(call rulec_instance_names,native/megalodon_module/mgm_instance.c,mgk_,cetta_mgm_dispatch)
SRC += native/megalodon_module/mgm_instance.c

# Its handles (tests/rulec/mgmodule/handles.metta): a theory kept, extended, read back, released, and
# every refusal (a stale, released or never issued handle; a handle of the wrong sort).
.PHONY: test-mgmodule
test-mgmodule: $(BIN) tests/rulec/mgmodule/handles.metta tests/rulec/mgmodule/handles.expected
	@mkdir -p runtime
	@$(call cetta_exec,./$(BIN)) --lang he tests/rulec/mgmodule/handles.metta > runtime/test-mgmodule.out 2>&1
	@diff -u tests/rulec/mgmodule/handles.expected runtime/test-mgmodule.out
	@echo "PASS: mgmodule keeps a theory under a handle, extends it through call-hold, never answers for the newer theory through an older handle, and refuses stale, released, unissued and mis-sorted handles"
# the instance's objects are compiled after its generated files
$(foreach variant,o stage0.o runtime-stats.o,native/megalodon_module/mgm_instance.$(BUILD_OBJ_TAG).$(variant)): $(MGK_GEN)/mgk_instance_names.h $(MGK_RULEC_OUTPUTS)

# The MMB stream reader compiled by rulec (tools/rulec) from its GSLT reader modules (Mettapedia
# metta/gslt/module/readers/{bytes,mm0/MMBStream.module}): the input boundary of the compiled MM0
# kernel module.  generated/ is written by tools/rulec/regen_mmb_reader_module.sh and validated
# there.  mrm_instance.c is the reader's instance: one translation unit with its own global names,
# exporting the table cetta_mmb_reader.
MMB_GEN = native/mmb_reader_module/generated
MMB_RULEC_OUTPUTS = $(addprefix $(MMB_GEN)/,mmb_reader.c mmb_reader_ids.h MMBStream.dag census.txt)
$(MMB_RULEC_OUTPUTS) &: $(MMB_GEN)/MMBStream.wire native/mmb_reader_module/mmb_reader.bindings native/mmb_reader_module/build.mk $(RULEC_TRACKED_DEPS) | $(RULEC_BIN) $(RULEC_VALIDATE_BIN)
	$(call rulec_tracked_module,$(MMB_GEN),MMBStream,mmb_reader.c,mmb_reader_ids.h,--functional --safepoint MMBReadCmdLoop \
		--cache-constants --bindings native/mmb_reader_module/mmb_reader.bindings)
$(MMB_GEN)/mmb_reader_instance_names.h: $(MMB_RULEC_OUTPUTS) native/mmb_reader_module/mrm_instance.c $(RULEC_INSTANCE_DEPS)
	$(call rulec_instance_names,native/mmb_reader_module/mrm_instance.c,mrm_,cetta_mmb_reader)
$(foreach variant,o stage0.o runtime-stats.o,native/mmb_reader_module/mrm_instance.$(BUILD_OBJ_TAG).$(variant)): $(MMB_GEN)/mmb_reader_instance_names.h $(MMB_RULEC_OUTPUTS)
SRC += native/mmb_reader_module/mrm_instance.c

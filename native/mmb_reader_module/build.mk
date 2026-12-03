# The MMB stream reader compiled by rulec (tools/rulec) from its GSLT reader modules (Mettapedia
# metta/gslt/module/readers/{bytes,mm0/MMBStream.module}): the input boundary of the compiled MM0
# kernel module.  generated/ is written by tools/rulec/regen_mmb_reader_module.sh and validated
# there.  mrm_instance.c is the reader's instance: one translation unit with its own global names,
# exporting the table cetta_mmb_reader.
SRC += native/mmb_reader_module/mrm_instance.c

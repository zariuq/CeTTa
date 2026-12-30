# Relative to CeTTa's src directory so a client can select its source tree.
CETTA_SYMBOL_FILES := symbol.c scalar_trie.c decimal_integer.c
CETTA_READER_FILES := parser.c $(CETTA_SYMBOL_FILES) atom.c binding/frame_identity.c name_key.c

# Bootstrap the compiler from the files listed by compiler-inputs.
CC ?= cc
CPPFLAGS ?=
CFLAGS ?= -O2 -g
WARN = -std=c11 -Wall -Wextra -Wpedantic -Werror
.DELETE_ON_ERROR:

# A client can link a compiled lexer into a second generation. The original
# C compiler and all of its generated inputs remain independently buildable.
CESTA_OUT ?= build
CESTA_LEXER ?= src/dfa.c
LIBSOURCES = src/base.c src/digest.c src/atom.c src/wire.c src/grammar.c \
	$(CESTA_LEXER) src/forest.c src/lr.c src/scope.c src/tree.c src/module.c \
	src/compile.c src/metadata.c src/view.c src/bind.c src/ctype.c src/elaborate.c
SOURCES = $(LIBSOURCES) src/main.c
DRIVERS = src/driver.c src/diagnose.c src/project.c src/lock.c src/checked.c \
	src/jit.c src/jit_params.c src/enum_use.c src/ownership.c src/ownership_body.c \
	src/ownership_counted.c src/ownership_contract.c src/ownership_link.c \
	src/ownership_signature.c src/link.c src/view_driver.c src/native.c src/macro.c \
	src/export.c src/layout.c src/operation.c src/table.c src/protocol.c \
	src/region.c src/sema.c src/records.c src/source.c src/pp.c
HEADERS = $(wildcard src/*.h)
MODULE_SYNTAX = grammar/TheoryModule.cf
C11_MODULES = grammar/CLex.module grammar/CExpr.module grammar/CDecl.module \
	grammar/CStmt.module grammar/CExternal.module
CPP_MODULES = grammar/CPreprocessing.module grammar/GNUPreprocessing.module
PROFILES = grammar/C11.profile grammar/CGNU.profile grammar/CGNUC11.profile \
	grammar/CClang.profile grammar/CClangC11.profile
PRESENTATIONS = presentations/CompactC.module presentations/CompactC2.module \
	presentations/CMeraStyle.module

.PHONY: all compiler-inputs
all: $(CESTA_OUT)/cesta

compiler-inputs:
	@printf '%s\n' $(sort $(SOURCES) $(DRIVERS) $(HEADERS) $(MODULE_SYNTAX) $(C11_MODULES) \
		$(CPP_MODULES) grammar/GNU.module $(PROFILES) $(PRESENTATIONS)) Makefile tools/embed.c

$(CESTA_OUT)/cesta-bootstrap: $(SOURCES) $(HEADERS) Makefile
	mkdir -p $(@D)
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) $(SOURCES) -o $@

build/embed: tools/embed.c Makefile
	mkdir -p build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) $< -o $@

$(CESTA_OUT)/C11.cf: $(CESTA_OUT)/cesta-bootstrap $(C11_MODULES) $(MODULE_SYNTAX)
	$< module-grammar $(MODULE_SYNTAX) grammar/CExternal.module C11 > $@

$(CESTA_OUT)/CGNU.cf: $(CESTA_OUT)/cesta-bootstrap $(CESTA_OUT)/C11.cf grammar/GNU.module $(MODULE_SYNTAX)
	$< module-grammar $(MODULE_SYNTAX) grammar/GNU.module CGNU > $@

$(CESTA_OUT)/CPPGNU.cf: $(CESTA_OUT)/cesta-bootstrap $(CPP_MODULES) $(MODULE_SYNTAX)
	$< module-grammar $(MODULE_SYNTAX) grammar/GNUPreprocessing.module CPPGNU > $@

$(CESTA_OUT)/language-data.c: build/embed $(CESTA_OUT)/C11.cf $(CESTA_OUT)/CGNU.cf $(CESTA_OUT)/CPPGNU.cf $(MODULE_SYNTAX) $(PROFILES) $(PRESENTATIONS)
	./build/embed C11Grammar $(CESTA_OUT)/C11.cf CGNUGrammar $(CESTA_OUT)/CGNU.cf CPPGNUGrammar $(CESTA_OUT)/CPPGNU.cf \
		TheoryModuleSyntax $(MODULE_SYNTAX) C11Profile grammar/C11.profile CGNUProfile grammar/CGNU.profile \
		CGNUC11Profile grammar/CGNUC11.profile CClangProfile grammar/CClang.profile \
		CClangC11Profile grammar/CClangC11.profile CompactCModule presentations/CompactC.module \
		CompactC2Module presentations/CompactC2.module CMeraStyleModule presentations/CMeraStyle.module > $@

$(CESTA_OUT)/cesta: $(SOURCES) $(DRIVERS) $(HEADERS) $(CESTA_OUT)/language-data.c Makefile
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) -Isrc -DCE_BUILTIN_LANGUAGES \
		$(SOURCES) $(DRIVERS) $(CESTA_OUT)/language-data.c -o $@

# A standalone source export needs no tests or external projects.
ifneq ($(wildcard tests/development.mk),)
include tests/development.mk
endif

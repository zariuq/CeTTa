# Bootstrap the compiler from the files listed by compiler-inputs.
CC ?= cc
CPPFLAGS ?=
CFLAGS ?= -O2 -g
WARN = -std=c11 -Wall -Wextra -Wpedantic -Werror
.DELETE_ON_ERROR:

LIBSOURCES = src/base.c src/digest.c src/atom.c src/wire.c src/grammar.c \
	src/dfa.c src/forest.c src/lr.c src/scope.c src/tree.c src/module.c \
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
all: build/cesta

compiler-inputs:
	@printf '%s\n' $(sort $(SOURCES) $(DRIVERS) $(HEADERS) $(MODULE_SYNTAX) $(C11_MODULES) \
		$(CPP_MODULES) grammar/GNU.module $(PROFILES) $(PRESENTATIONS)) Makefile tools/embed.c

build/cesta-bootstrap: $(SOURCES) $(HEADERS) Makefile
	mkdir -p build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) $(SOURCES) -o $@

build/embed: tools/embed.c Makefile
	mkdir -p build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) $< -o $@

build/C11.cf: build/cesta-bootstrap $(C11_MODULES) $(MODULE_SYNTAX)
	./build/cesta-bootstrap module-grammar $(MODULE_SYNTAX) grammar/CExternal.module C11 > $@

build/CGNU.cf: build/cesta-bootstrap build/C11.cf grammar/GNU.module $(MODULE_SYNTAX)
	./build/cesta-bootstrap module-grammar $(MODULE_SYNTAX) grammar/GNU.module CGNU > $@

build/CPPGNU.cf: build/cesta-bootstrap $(CPP_MODULES) $(MODULE_SYNTAX)
	./build/cesta-bootstrap module-grammar $(MODULE_SYNTAX) grammar/GNUPreprocessing.module CPPGNU > $@

build/language-data.c: build/embed build/C11.cf build/CGNU.cf build/CPPGNU.cf $(MODULE_SYNTAX) $(PROFILES) $(PRESENTATIONS)
	./build/embed C11Grammar build/C11.cf CGNUGrammar build/CGNU.cf CPPGNUGrammar build/CPPGNU.cf \
		TheoryModuleSyntax $(MODULE_SYNTAX) C11Profile grammar/C11.profile CGNUProfile grammar/CGNU.profile \
		CGNUC11Profile grammar/CGNUC11.profile CClangProfile grammar/CClang.profile \
		CClangC11Profile grammar/CClangC11.profile CompactCModule presentations/CompactC.module \
		CompactC2Module presentations/CompactC2.module CMeraStyleModule presentations/CMeraStyle.module > $@

build/cesta: $(SOURCES) $(DRIVERS) $(HEADERS) build/language-data.c Makefile
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) -Isrc -DCE_BUILTIN_LANGUAGES \
		$(SOURCES) $(DRIVERS) build/language-data.c -o $@

# A standalone source export needs no tests or external projects.
ifneq ($(wildcard tests/development.mk),)
include tests/development.mk
endif

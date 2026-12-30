# Build with a C11 compiler from this directory alone.
.DEFAULT_GOAL := all
BUILD ?= build
CFLAGS ?= -O2 -std=c11 -Wall -Wextra -Werror
TISA_BUILD := $(BUILD)
include build.mk

.PHONY: all check tisarun
all: $(TISA_LIBRARY) $(TISA_TOOL)
tisarun: $(TISA_RUNNER)
check: $(BUILD)/test-client
	$<

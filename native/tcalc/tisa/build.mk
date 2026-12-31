# Source and object list shared by the standalone archive and the matcher.
# The including makefile chooses the compiler and the directory for objects.
TISA_DIR := $(dir $(lastword $(MAKEFILE_LIST)))
TISA_INCLUDES := -I$(TISA_DIR) -I$(TISA_DIR)text
TISA_HEADERS := $(addprefix $(TISA_DIR),tisa.h tisa_rows.h tisa_shapes.h tisa_builder.h tisa_flow.h \
	tisa_ref.h tisa_x86.h tisa_print.h text/tisa_load.h)
TISA_NATIVE_SOURCES := $(addprefix $(TISA_DIR),tisa_ref.c tisa_x86.c tisa_code.c)
TISA_SOURCES := $(TISA_NATIVE_SOURCES) $(TISA_DIR)tisa_print.c $(TISA_DIR)text/tisa_load.c
TISA_OBJECTS := $(addprefix $(TISA_BUILD)/,$(notdir $(TISA_SOURCES:.c=.o)))
TISA_CC ?= $(CC)
TISA_CFLAGS ?= $(CFLAGS)
TISA_CPPFLAGS ?= $(CPPFLAGS)
TISA_LIBRARY ?= $(TISA_BUILD)/libtisa.a
TISA_TOOL ?= $(TISA_BUILD)/tisa
TISA_RUNNER ?= $(TISA_BUILD)/tisarun

$(TISA_BUILD)/tisa_load.o: $(TISA_DIR)text/tisa_load.c
$(TISA_BUILD)/tisa_print.o: $(TISA_DIR)tisa_print.c
$(TISA_BUILD)/tisa_ref.o: $(TISA_DIR)tisa_ref.c
$(TISA_BUILD)/tisa_x86.o: $(TISA_DIR)tisa_x86.c
$(TISA_BUILD)/tisa_code.o: $(TISA_DIR)tisa_code.c
$(TISA_OBJECTS): $(TISA_HEADERS) $(TISA_DIR)build.mk
	@mkdir -p $(@D)
	$(TISA_CC) $(TISA_CPPFLAGS) $(TISA_CFLAGS) $(TISA_INCLUDES) -c $(filter %.c,$^) -o $@

$(TISA_LIBRARY): $(TISA_OBJECTS)
	@mkdir -p $(@D)
	$(AR) rcs $@.new $(TISA_OBJECTS) && mv $@.new $@

$(TISA_TOOL): $(TISA_DIR)tisa_main.c $(TISA_LIBRARY)
	$(TISA_CC) $(TISA_CPPFLAGS) $(TISA_CFLAGS) $(TISA_INCLUDES) $^ -o $@

# Keep the reference interpreter out of the default library and image tool.
$(TISA_RUNNER): $(TISA_DIR)tisa_main.c $(TISA_DIR)text/tisa_cases.c $(TISA_SOURCES) \
		$(TISA_HEADERS) $(TISA_DIR)text/tisa_cases.h $(TISA_DIR)build.mk
	@mkdir -p $(@D)
	$(TISA_CC) $(TISA_CPPFLAGS) $(TISA_CFLAGS) $(TISA_INCLUDES) -DTISA_DEV_REFERENCE=1 $(filter %.c,$^) -o $@

$(TISA_BUILD)/test-client: $(TISA_DIR)test_client.c $(TISA_LIBRARY)
	$(TISA_CC) $(TISA_CPPFLAGS) $(TISA_CFLAGS) $(TISA_INCLUDES) -UNDEBUG $^ -o $@

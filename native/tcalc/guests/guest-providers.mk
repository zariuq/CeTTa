# The two issuers share one Transform implementation. Only provider entry
# points cross the library boundary, so an embedding host can have its own
# Transform implementation and allocator symbols.
CC ?= cc
AR ?= ar
OBJCOPY ?= objcopy
GUEST_BUILD ?= build/guest-providers
GUEST_CFLAGS ?= -O2 -std=gnu11 -Wall -Wextra -Werror
guest_parts := $(addprefix $(GUEST_BUILD)/,world.o dedukti.o megalodon.o flat.o)
guest_core := $(GUEST_BUILD)/issuers.o

.PHONY: all
all: $(GUEST_BUILD)/libtcalc_guests.a $(GUEST_BUILD)/libtcalc_guests.so.1

$(GUEST_BUILD):
	mkdir -p "$@"

$(GUEST_BUILD)/world.o: tcalc.c | $(GUEST_BUILD)
	$(CC) $(CPPFLAGS) $(GUEST_CFLAGS) -fPIC -MMD -MP -c $< -o $@

$(GUEST_BUILD)/dedukti.o: dk_tcalc.c | $(GUEST_BUILD)
	$(CC) $(CPPFLAGS) $(GUEST_CFLAGS) -fPIC -MMD -MP -DTC_DK_EMBEDDED -c $< -o $@

$(GUEST_BUILD)/megalodon.o: mg_tcalc.c | $(GUEST_BUILD)
	$(CC) $(CPPFLAGS) $(GUEST_CFLAGS) -fPIC -MMD -MP -DTC_MG_EMBEDDED -c $< -o $@

$(GUEST_BUILD)/flat.o: compiled/ordinary_flat_cesta_runtime.S compiled/ordinary_flat_cesta_linked.text | $(GUEST_BUILD)
	$(CC) -c -Wa,-I,compiled $< -o $@

$(guest_core): $(guest_parts) guest-providers.mk
	$(CC) -nostdlib -r $(guest_parts) -o "$@.tmp"
	$(OBJCOPY) --keep-global-symbol=tcg_mg_provider_v1 --keep-global-symbol=tcg_dk_provider_v1 --keep-global-symbol=tcg_dk_operation "$@.tmp" "$@"
	$(RM) "$@.tmp"

$(GUEST_BUILD)/libtcalc_guests.a: $(guest_core)
	$(AR) rcs $@ $<

$(GUEST_BUILD)/libtcalc_guests.so.1: $(guest_core)
	$(CC) -shared -pthread -Wl,-z,defs,-soname,libtcalc_guests.so.1 -o $@ $<

-include $(guest_parts:.o=.d)

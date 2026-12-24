# Standalone native library using the source list of native/hol_light/build.mk.
# All generated files go under OUT.
include native/hol_light/build.mk

.PHONY: private
private:
	@test -n "$(OUT)" && test -n "$(TASK_SRC)"
	@set -eu; \
	for source in $(HOL_LIGHT_CORE_SRC); do \
	    $(CC) $(CPPFLAGS) $(CFLAGS) -O2 -std=c11 -D_POSIX_C_SOURCE=200809L \
	        -I. -Inative/hol_light -c "$$source" -o "$(OUT)/$$(basename "$$source").o"; \
	done; \
	$(CC) $(CPPFLAGS) $(CFLAGS) -O2 -std=c11 -D_POSIX_C_SOURCE=200809L -Inative/hol_light \
	    "$(TASK_SRC)/judge.c" "$(OUT)"/*.o $(LDFLAGS) -lpthread -o "$(OUT)/bin/judge"; \
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -O3 -std=c++17 -Inative/hol_light \
	    "$(TASK_SRC)/convert.cpp" "$(OUT)"/*.o $(LDFLAGS) -lpthread -lzstd -o "$(OUT)/bin/convert"

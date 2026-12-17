# Compiled Python 3.15: its stages (Ast.module, Scope.module, Core.module) and its machine
# (Machine.module) compiled by CeTTa's generic rulec C target into one program, validated by
# rulec_validate: each stage's rewrite a closed entry of the program, its host relations compiled from
# the MeTTa functions that realize them (--functions: langdef/python/host_literals.metta ...), the
# grounded operations those call native/rule_components/rc_metta_ops.h.  The stage programs run their
# stages as the program's own nested entries (langdef/python/stage_entries.metta), so a stage's tree
# never leaves the program; the PeTTa lane asks the same functions through the compiled stage module
# "python_stages" (native/compiled_stage_module.c, declared below by tools/compiled_languages.sh).  The
# lowering (Lower.module, a text stage) is an instance of its own.  Each instance's translation unit is
# written by tools/rulec/instance_unit.sh, its names by tools/rulec/instance_names.sh.
#
# Python is experimental and opt-in (ENABLE_LANG_PYTHON=1): only then are its instances compiled and
# linked into the binary and its registry entries declared (the registry's units and its own see the
# setting; no other unit does, so a build with Python reuses every other object of the build without
# it); otherwise the registry says the build leaves it out, so --lang python is refused with that
# reason.  Its tracked generated headers (the lowering's signature,
# the native interface) are rules of every build, so check-generated compares them in every build.

PYTHON_GEN_C_DIR = runtime/generated/python
PYTHON_HOST_NATIVE_C = $(PYTHON_GEN_C_DIR)/host_v1.generated.c
PYTHON_HOST_NATIVE_NAMES = $(PYTHON_GEN_C_DIR)/host_v1_names.h
PYTHON_LOWER_NATIVE_C = $(PYTHON_GEN_C_DIR)/lower_v1.generated.c
PYTHON_LOWER_NATIVE_NAMES = $(PYTHON_GEN_C_DIR)/lower_v1_names.h
# each instance's translation unit, written from its declaration below (tools/rulec/instance_unit.sh)
PYTHON_LOWER_UNIT = $(PYTHON_GEN_C_DIR)/lower_instance.c
PYTHON_HOST_UNIT = $(PYTHON_GEN_C_DIR)/host_instance.c

PYTHON_STAGE_COMMON_DEPS = \
	native/rule_runtime/rc_rt.c native/rule_runtime/rc_rt.h \
	native/rule_components/rc_atoms.c native/rule_components/rc_atoms.h src/byte_source.h src/utf8.h \
	native/rule_components/rc_cetta_bridge.h native/rule_components/rc_stage.h \
	native/rule_components/rc_metta_ops.h native/rule_components/rc_metta_ops_decls.h

# The lowering stage's signature as C, by tools/rulec/stage_signature.metta from the
# presentations the stage is compiled from (its rules first): the symbols and
# constructors its host names, its entry, and the positions it reads as
# constructors, which say how a term is lifted into the stage.
PYTHON_SIGNATURE_GENERATOR = tools/rulec/stage_signature.metta
PYTHON_LOWER_SIGNATURE = native/python/generated/lower_signature_v1.h
PYTHON_SIGNATURES = $(PYTHON_LOWER_SIGNATURE)

# The native interface of lowered Python, from its declaration: the header
# lowered code includes, and the runtime (the native lane,
# native/rule_components/rc_native_lane.h, with the interface's operations),
# which the host's instance includes.
PYTHON_NATIVE_ABI_GENERATOR = tools/native_abi_v1.metta
PYTHON_NATIVE_ABI_H = native/python/generated/py_native_abi_v1.h
PYTHON_NATIVE_RT_INC = native/python/generated/py_native_rt_v1.inc
PYTHON_NATIVE_ABI_GENERATED = $(PYTHON_NATIVE_ABI_H) $(PYTHON_NATIVE_RT_INC)

$(PYTHON_NATIVE_ABI_GENERATED) &: $(PYTHON_NATIVE_ABI_GENERATOR) langdef/python/NativeAbi.metta | $(BASE_CONFIG_BIN)
	@mkdir -p $(dir $(PYTHON_NATIVE_ABI_H))
	@./$(BASE_CONFIG_BIN) --lang petta --no-results $(PYTHON_NATIVE_ABI_GENERATOR) $(PYTHON_NATIVE_ABI_H).new \
		$(PYTHON_NATIVE_RT_INC).new langdef/python/NativeAbi.metta
	@test -s $(PYTHON_NATIVE_ABI_H).new && test -s $(PYTHON_NATIVE_RT_INC).new
	@mv $(PYTHON_NATIVE_ABI_H).new $(PYTHON_NATIVE_ABI_H)
	@mv $(PYTHON_NATIVE_RT_INC).new $(PYTHON_NATIVE_RT_INC)

# $(1) the entry mode, $(2) the host's reads ("none" for none); the sources
# are the prerequisites after the generator.
define python_stage_signature
	@mkdir -p $(dir $@)
	@./$(BASE_CONFIG_BIN) --lang petta --no-results $(PYTHON_SIGNATURE_GENERATOR) $@.new $(1) $(2) \
		$(filter-out $(PYTHON_SIGNATURE_GENERATOR),$^)
	@test -s $@.new && mv $@.new $@
endef

$(PYTHON_LOWER_SIGNATURE): $(PYTHON_SIGNATURE_GENERATOR) langdef/python/generated/lower_rules_v1.metta \
		langdef/python/LowerHost.metta | $(BASE_CONFIG_BIN)
	$(call python_stage_signature,python-lower:rewrite:10,none)

ifeq ($(ENABLE_LANG_PYTHON),1)
# The instances' declarations: the components each uses and its entries (tools/rulec/instance_unit.sh).
# Lower is a text stage (Lower.module's C text); the host carries the effects, the heap, the native lane,
# the pipeline, and answers every function by name (the compiled pipeline's and the stage module's).
PYTHON_UNIT_DEPS = tools/rulec/instance_unit.sh native/python/build.mk
$(PYTHON_LOWER_UNIT): $(PYTHON_UNIT_DEPS)
	@mkdir -p $(dir $@)
	@sh tools/rulec/instance_unit.sh $@ $(PYTHON_LOWER_NATIVE_NAMES) $(PYTHON_LOWER_NATIVE_C) \
		stage=$(PYTHON_LOWER_SIGNATURE) text-stage=cetta_py_lower_module
$(PYTHON_HOST_UNIT): $(PYTHON_UNIT_DEPS)
	@mkdir -p $(dir $@)
	@sh tools/rulec/instance_unit.sh $@ $(PYTHON_HOST_NATIVE_NAMES) $(PYTHON_HOST_NATIVE_C) \
		effects heap lane=$(PYTHON_NATIVE_RT_INC) pipeline provide=cetta_py_host_linked:4194304

# Where the standard library's modules written in Python come from: a CPython 3.15 installation's Lib
# (PYTHON_STDLIB, by default PYTHON3's, else python3.15 on PATH), searched after the program's
# directory; CETTA_PY_STDLIB in the environment replaces it at run time (a list separated by colons,
# as a search path is).
ifeq ($(origin PYTHON_STDLIB),undefined)
PYTHON_STDLIB_PYTHON := $(or $(PYTHON3),$(shell command -v python3.15 2>/dev/null))
PYTHON_STDLIB := $(if $(PYTHON_STDLIB_PYTHON),$(shell $(PYTHON_STDLIB_PYTHON) -I -c 'import sysconfig; print(sysconfig.get_paths()["stdlib"])' 2>/dev/null))
endif
# the configured directories, rewritten only when they change, so a change rebuilds what reads them
PYTHON_STDLIB_SETTING = $(PYTHON_GEN_C_DIR)/stdlib_setting.txt
$(PYTHON_STDLIB_SETTING): FORCE
	@mkdir -p $(dir $@)
	@printf '%s\n' '$(PYTHON_STDLIB)' > $@.new
	@if cmp -s $@.new $@; then rm -f $@.new; else mv $@.new $@; fi

# Python's entries in the build's compiled languages (the Makefile's registry rule,
# tools/compiled_languages.sh): Python's manifest (name PythonV1) is answered by the host's instance, and
# the PeTTa lane's stage operations (lib/python_stages.metta, __cetta_lib_pystage_*) by the host's own
# (langdef/python/stage_entries.metta); image-rows reads a heap snapshot as rows, for a lane that keeps
# its heap in spaces; library-paths is the standard library's directories (above), compiler the
# identity of the compiled host that compiles a module (PYTHON_HOST_IDENTITY), which keys the compiled
# modules' cache.
COMPILED_LANGUAGE_DEPS += native/python/build.mk $(PYTHON_STDLIB_SETTING) $(PYTHON_HOST_IDENTITY)
COMPILED_LANGUAGE_PREPARE += py_compiler=$$(cat $(PYTHON_HOST_IDENTITY)); \
	test -n "$$py_compiler";
COMPILED_LANGUAGE_SPECS += \
	language=PythonV1,cetta_py_host_linked \
	stages=python_stages,__cetta_lib_pystage_,py-stage:none \
	op=ast-rewrite,linked,1,cetta_py_host_linked,pystage:ast-rewrite \
	op=scope-rewrite,linked,1,cetta_py_host_linked,pystage:scope-rewrite \
	op=finally-warnings,linked,1,cetta_py_host_linked,pystage:finally-warnings \
	op=core-of,linked,3,cetta_py_host_linked,pystage:core-of op=image-rows,image,1 \
	"op=library-paths,setting,0,CETTA_PY_STDLIB,$$(cat $(PYTHON_STDLIB_SETTING))" \
	"op=compiler,constant,0,$$py_compiler"
PYTHON_STAGES_SRC = $(PYTHON_HOST_UNIT) \
	$(PYTHON_LOWER_UNIT)
SRC += $(PYTHON_STAGES_SRC)
COMPILED_LANGUAGE_INSTANCE_SRC += $(PYTHON_STAGES_SRC)

.PRECIOUS: $(PYTHON_LOWER_NATIVE_C) $(PYTHON_LOWER_NATIVE_NAMES) \
	$(PYTHON_HOST_NATIVE_C) $(PYTHON_HOST_NATIVE_NAMES)

$(PYTHON_LOWER_NATIVE_C): langdef/python/generated/lower_rules_v1.metta \
		langdef/python/LowerHost.metta langdef/python/CoreAnalysis.metta langdef/python/host_lower.metta \
		langdef/python/NativeAbi.metta \
		$(LANGDEF_COMPILER_V1_BIN) $(RULEC_VALIDATE_BIN) native/python/build.mk
	@mkdir -p $(dir $@)
	@set -eu; \
	work=$$(mktemp -d "$(dir $@).low.XXXXXX"); \
	trap 'rm -rf -- "$$work"' EXIT; \
	out="$$work/$(notdir $@)"; \
	$(LANGDEF_COMPILER_V1_BIN) petta-direct --target c \
		--source langdef/python/generated/lower_rules_v1.metta \
		--source langdef/python/LowerHost.metta \
		--source langdef/python/CoreAnalysis.metta \
		--functions langdef/python/host_lower.metta \
		--functions langdef/python/NativeAbi.metta \
		--function-entry text-stage:vocabulary#0 \
		--closed-entry-mode python-lower:rewrite:10 --out "$$out" >/dev/null; \
	$(RULEC_VALIDATE_BIN) "$$out.wire" "$$out.dag" "$$out" >/dev/null; \
	for f in wire dag census bindings; do mv -- "$$out.$$f" "$@.$$f"; done; \
	mv -- "$$out" "$@"

$(PYTHON_LOWER_NATIVE_NAMES): $(PYTHON_LOWER_UNIT) $(PYTHON_LOWER_SIGNATURE) \
		native/rule_components/rc_text_stage.h native/rule_components/rc_lowered_module.h $(PYTHON_NATIVE_ABI_H) \
		$(PYTHON_LOWER_NATIVE_C) $(PYTHON_STAGE_COMMON_DEPS) \
		tools/rulec/instance_names.sh native/python/build.mk
	@mkdir -p $(dir $@)
	@set -eu; \
	work=$$(mktemp -d "$(dir $@).lown.XXXXXX"); \
	trap 'rm -rf -- "$$work"' EXIT; \
	mkdir -p "$$work/$(dir $@)"; \
	cp "$(PYTHON_LOWER_NATIVE_C)" "$$work/$(PYTHON_LOWER_NATIVE_C)"; \
	sh tools/rulec/instance_names.sh $(PYTHON_LOWER_UNIT) "$$work/$@" pylow_ \
		"cetta_py_lower_module" \
		-O0 -std=c11 -D_GNU_SOURCE -pthread -I"$$work" -I. -Isrc >/dev/null; \
	mv -- "$$work/$@" "$@"

# The program: the machine (Machine.module's rules, MachineHost.metta's relations) and the stages it
# runs before it, each a presentation with its host (Ast.module with AstHost.metta and the host terms,
# Scope.module with ScopeHost.metta, Core.module with CoreHost.metta), their relations compiled from the
# authored functions that realize them (the runtime's: host_runtime, host_objects, host_slots,
# builtin_types; the stages': host_literals, host_scope, host_core), the stage programs the pipeline
# runs (ast.metta, scope.metta, core.metta, run.metta, refusal.metta, lib/petta's system and fs) with
# their stage operations (stage_entries.metta); each stage's rewrite a closed entry the stage
# operations run nested; the heap's operations (heap:) the host's
# (native/mutstore/mutstore_metta_ops.h), syntax: CeTTa's native module.
PYTHON_HOST_SOURCES = langdef/python/generated/machine_rules_v1.metta langdef/python/MachineHost.metta \
	langdef/python/generated/ast_rules_v1.metta langdef/python/AstHost.metta lib/host_terms.metta \
	langdef/python/generated/scope_rules_v1.metta langdef/python/ScopeHost.metta \
	langdef/python/generated/core_rules_v1.metta langdef/python/CoreHost.metta
PYTHON_HOST_FUNCTIONS = langdef/python/host_runtime.metta langdef/python/host_objects.metta \
	langdef/python/host_slots.metta langdef/python/builtin_types.metta \
	langdef/python/host_literals.metta langdef/python/host_scope.metta langdef/python/host_core.metta \
	langdef/python/ast.metta langdef/python/scope.metta langdef/python/core.metta \
	langdef/python/stage_entries.metta \
	langdef/python/run.metta langdef/python/refusal.metta lib/petta/system.metta lib/petta/fs.metta
# the closed entries: the machine's, which keeps the safepoint, and each stage's
PYTHON_HOST_ENTRY_MODES = python-machine:rewrite:10 python-ast:rewrite:10 python-scope:rewrite:10 \
	python-core:rewrite:10
PYTHON_HOST_COMMON_DEPS = $(PYTHON_STAGE_COMMON_DEPS) \
	native/rule_components/rc_metta_effects.h native/rule_components/rc_metta_effects_decls.h \
	native/mutstore/mutstore_metta_ops.h native/mutstore/mutstore_metta_decls.h \
	native/rule_components/rc_native_lane.h native/rule_components/rc_lowered_module.h $(PYTHON_NATIVE_ABI_GENERATED) \
	native/rule_components/rc_linked.h native/rule_components/rc_native_lane_decls.h \
	native/rule_components/rc_pipeline.h native/rule_components/rc_pipeline_decls.h native/compiled_pipeline.h

# the machine host's functions the native lane calls (langdef/python/NativeAbi.metta's abi:host)
PYTHON_HOST_NATIVE_ENTRIES = pyrt:eval\#2 pyrt:atom\#2 pyrt:store\#3 pyrt:delete\#2 pyrt:truth\#2 \
	pyrt:native-raise\#3 pyrt:propagating\#1 pyrt:tb-here-again\#3 pyrt:handle\#1 pyrt:unhandle\#0 \
	pyrt:handled-now\#0 pyrt:enter-manager\#1 pyrt:with-exit\#2 pyrt:with-exit-method\#3 pyrt:module-frame\#1 pyrt:report\#1 \
	pyrt:local-value\#3 pyrt:run-to-value\#2 pyrt:frame-at\#3 pyrt:warn-at\#4 pyrt:exc\#2 \
	pyrt:plan-getattr\#2 pyrt:plan-setattr\#2 pyrt:plan-method\#2 pyrt:plan-call\#2 pyrt:call\#2 pyrt:plan-with\#2 pyrt:isinstance-fixed\#2 pyrt:init-result-error\#1 \
	pyrt:after-collection\#0
# the stages' entries and the refusal the compiled pipeline asks (langdef/python/langdef.metta), and
# the stage operations the PeTTa lane asks through the stage module (lib/python_stages.metta)
PYTHON_HOST_PIPELINE_ENTRIES = python:ast-of-cst\#1 python:scope-of-ast\#1 python:core-of-main\#1 python:run\#1 \
	python:image\#1 python:lib-image\#1 python:refuse\#3 \
	pystage:ast-rewrite\#1 pystage:scope-rewrite\#1 pystage:finally-warnings\#1 pystage:core-of\#3

$(PYTHON_HOST_NATIVE_C): $(PYTHON_HOST_SOURCES) $(PYTHON_HOST_FUNCTIONS) langdef/python/interned_strings.metta \
		$(LANGDEF_COMPILER_V1_BIN) $(RULEC_VALIDATE_BIN) native/python/build.mk
	@mkdir -p $(dir $@)
	@set -eu; \
	work=$$(mktemp -d "$(dir $@).host.XXXXXX"); \
	trap 'rm -rf -- "$$work"' EXIT; \
	out="$$work/$(notdir $@)"; \
	$(LANGDEF_COMPILER_V1_BIN) petta-direct --target c \
		$(foreach f,$(PYTHON_HOST_SOURCES),--source $(f)) \
		$(foreach f,$(PYTHON_HOST_FUNCTIONS),--functions $(f)) \
		$(foreach f,$(PYTHON_HOST_NATIVE_ENTRIES),--function-entry $(f)) \
		$(foreach f,$(PYTHON_HOST_PIPELINE_ENTRIES),--function-entry $(f)) \
		--host-namespace heap: --host-namespace native: --host-namespace pipeline:current-sources#0 \
		--host-namespace pipeline:current-manifests#0 --host-namespace pipeline:program-args#0 \
		--native-namespace syntax: \
		$(foreach m,$(PYTHON_HOST_ENTRY_MODES),--closed-entry-mode $(m)) \
		--safepoint python-machine:rewrite:10 --out "$$out" >/dev/null; \
	$(RULEC_VALIDATE_BIN) "$$out.wire" "$$out.dag" "$$out" >/dev/null; \
	for f in wire dag census bindings; do mv -- "$$out.$$f" "$@.$$f"; done; \
	mv -- "$$out" "$@"

# The compiled host's identity: the SHA-256 of its C (the rules as rulec lowered them), of the runtime
# it is compiled with, and of the lowering's C and the headers a lowered module includes (the native
# interface's, and the layouts it shares with the runtime: an entry keeps the module's lowered tables
# beside its code).  It keys the compiled modules' cache (pystage:compiler), so a host whose rules,
# their C, its runtime or its lowering changed never reads a module an earlier host compiled
# (test-python-cache-identity).
PYTHON_HOST_IDENTITY = $(PYTHON_GEN_C_DIR)/host_identity.txt
PYTHON_LOWERED_HEADERS = $(PYTHON_NATIVE_ABI_H) src/generated/cetta_layout_words.generated.h src/call_outcome_record.h \
	native/mutstore/mutstore_caches.h
$(PYTHON_HOST_IDENTITY): $(PYTHON_HOST_NATIVE_C) $(PYTHON_HOST_COMMON_DEPS) $(PYTHON_LOWER_NATIVE_C) $(PYTHON_LOWERED_HEADERS)
	@mkdir -p $(dir $@)
	@cat $^ | sha256sum | cut -c1-64 > $@.new
	@if cmp -s $@.new $@; then rm -f $@.new; else mv $@.new $@; fi

$(PYTHON_HOST_NATIVE_NAMES): $(PYTHON_HOST_UNIT) $(PYTHON_HOST_NATIVE_C) \
		$(PYTHON_HOST_COMMON_DEPS) tools/rulec/instance_names.sh native/python/build.mk
	@mkdir -p $(dir $@)
	@set -eu; \
	work=$$(mktemp -d "$(dir $@).hostn.XXXXXX"); \
	trap 'rm -rf -- "$$work"' EXIT; \
	mkdir -p "$$work/$(dir $@)"; \
	cp "$(PYTHON_HOST_NATIVE_C)" "$$work/$(PYTHON_HOST_NATIVE_C)"; \
	sh tools/rulec/instance_names.sh $(PYTHON_HOST_UNIT) "$$work/$@" pyhostm_ \
		"cetta_py_host_linked cetta_py_host_linked_chain" \
		-O0 -std=c11 -D_GNU_SOURCE -pthread -DCETTA_BUILD_WITH_GMP=$(ENABLE_GMP) -I"$$work" -I. -Isrc >/dev/null; \
	mv -- "$$work/$@" "$@"

$(foreach variant,o stage0.o runtime-stats.o,$(PYTHON_GEN_C_DIR)/host_instance.$(BUILD_OBJ_TAG).$(variant)): \
		$(PYTHON_HOST_NATIVE_C) $(PYTHON_HOST_NATIVE_NAMES) $(PYTHON_HOST_COMMON_DEPS)
$(foreach variant,o stage0.o runtime-stats.o,$(PYTHON_GEN_C_DIR)/lower_instance.$(BUILD_OBJ_TAG).$(variant)): \
		$(PYTHON_LOWER_NATIVE_C) $(PYTHON_LOWER_NATIVE_NAMES) $(PYTHON_LOWER_SIGNATURE) \
		native/rule_components/rc_text_stage.h native/rule_components/rc_lowered_module.h $(PYTHON_NATIVE_ABI_H) $(PYTHON_STAGE_COMMON_DEPS)
else
# a build without Python: its manifest is refused, the setting that builds it named
COMPILED_LANGUAGE_ABSENT_SPECS += absent=PythonV1,Python,ENABLE_LANG_PYTHON=1
endif
# The default build's registry (the one every link but a build's binary reads) leaves Python out.
COMPILED_LANGUAGE_DEFAULT_SPECS += absent=PythonV1,Python,ENABLE_LANG_PYTHON=1
COMPILED_LANGUAGE_KEYS += python=$(ENABLE_LANG_PYTHON)

#ifndef CETTA_MODULE_VALUE_INTERNAL_V1_H
#define CETTA_MODULE_VALUE_INTERNAL_V1_H

#include "module_value_v1.h"

#define MODULE_TUPLE_CATEGORY_PREFIX_V1 "$module:tuple:"

/* Module values are walked recursively. A list written as a cons term nests
 * one level per element, so the bound must admit whole language packages;
 * it remains a C stack bound, not a semantic limit. */
#define MODULE_STRUCTURAL_DEPTH_V1 4096u
typedef struct { Atom **items; size_t len, capacity; } ModuleValuesV1;
typedef struct {
    Arena *arena;
    uint32_t remaining;
    uint32_t depth;
    Atom *site, *refusal, *source;
    ModuleValuesV1 sites;
} ModuleWorkV1;

bool module_form_v1(const Atom *, const char *, size_t);
bool module_string_v1(const Atom *);
Atom *module_make_v1(Arena *, const char *, Atom *const *, size_t);
bool module_fail_v1(ModuleWorkV1 *, const char *, const char *);
bool module_spend_v1(ModuleWorkV1 *);
bool module_push_v1(ModuleWorkV1 *, ModuleValuesV1 *, Atom *);
void module_clear_v1(ModuleValuesV1 *);
Atom *module_list_v1(Arena *, const ModuleValuesV1 *);
bool module_unlist_v1(ModuleWorkV1 *, Atom *, ModuleValuesV1 *);
Atom *module_text_v1(ModuleWorkV1 *, Atom *);
Atom *module_category_name_v1(ModuleWorkV1 *, Atom *);
Atom *module_site_v1(ModuleWorkV1 *, Atom *, Atom *);
Atom *module_core_v1(ModuleWorkV1 *, Atom *, Atom *);
Atom *cetta_module_portable_v1_core(ModuleWorkV1 *, Atom *, Atom *);
bool cetta_module_portable_v1_read(Arena *, Atom *, Atom *, uint32_t, Atom **, Atom **);
bool cetta_module_portable_v1_write(Arena *, Atom *, uint32_t, Atom **, Atom **);
bool module_portable_check_decoded_v1(Arena *, Atom *source, Atom *record, uint32_t, Atom **, Atom **);
Atom *module_interpret_v1(ModuleWorkV1 *, Atom *, Atom *, Atom *);

#endif

#include "library_work.h"
#include "eval.h"
#include "shared_transition.h"
#include "space.h"
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

static bool source_field_equal(Atom *field, const char *text) {
    size_t length = strlen(text);
    return field && field->kind == ATOM_GROUNDED && field->ground.gkind == GV_STRING &&
           atom_string_len(field) == length && !memcmp(field->ground.sval, text, length);
}

/* The same protected view supplies capture and validation. Epochs retain
 * complete decimal uint64 fields; checking does not allocate another token. */
static Atom *source_view(Arena *arena, Space *self, Atom *reference, Atom *expected, bool require) {
    if (reference && reference->kind == ATOM_SYMBOL && eval_current_registry) {
        if (atom_is_symbol(reference, "&self") && self) reference = atom_space(arena, self);
        else {
            Registry *registry = eval_current_registry();
            if (registry) reference = registry_lookup_id(registry, reference->sym_id);
        }
    }
    if (!reference || reference->kind != ATOM_GROUNDED ||
        reference->ground.gkind != GV_SPACE)
        return atom_expr2(arena, atom_symbol(arena, "Work:Fault"), atom_symbol(arena, "InvalidSource"));
    Space *source = eval_resolve_space_read
        ? eval_resolve_space_read(reference->ground.ptr) : NULL;
    CETTA_SCOPED_SPACE_READ(transition, source);
    if (!source)
        return atom_expr2(arena, atom_symbol(arena, "Work:Fault"), atom_symbol(arena, "ClosedSource"));
    SpaceReadToken read = space_read_token(source);
    if (require && (!eval_transaction_require_source || !eval_transaction_require_source(source, &read)))
        return atom_expr2(arena, atom_symbol(arena, "Work:Fault"), atom_symbol(arena, "MissingTransactionSource"));
    if (!read.instance_id)
        return atom_expr2(arena, atom_symbol(arena, "Work:Fault"), atom_symbol(arena, "ClosedSource"));
    if (read.base_dependency_epoch == UINT64_MAX)
        return atom_expr2(arena, atom_symbol(arena, "Work:Fault"), atom_symbol(arena, "UnsupportedSourceView"));
    char identity[32], revision[32], dependencies[32];
    snprintf(identity, sizeof(identity), "%" PRIu64, read.instance_id);
    snprintf(revision, sizeof(revision), "%" PRIu64, read.revision);
    snprintf(dependencies, sizeof(dependencies), "%" PRIu64, read.base_dependency_epoch);
    if (expected) {
        if (expected->kind != ATOM_EXPR || expected->expr.len != 4u ||
            !atom_is_symbol(expected->expr.elems[0], "Work:SourceEpoch"))
            return atom_expr2(arena, atom_symbol(arena, "Work:Fault"), atom_symbol(arena, "InvalidSourceEpoch"));
        bool same = source_field_equal(expected->expr.elems[1], identity) &&
                    source_field_equal(expected->expr.elems[2], revision) &&
                    source_field_equal(expected->expr.elems[3], dependencies);
        return atom_symbol(arena, same ? "Work:Current" : "Work:Changed");
    }
    Atom *fields[] = {atom_symbol(arena, "Work:SourceEpoch"),
        atom_string(arena, identity), atom_string(arena, revision), atom_string(arena, dependencies)};
    return atom_expr(arena, fields, 4u);
}

bool cetta_work_module_call(struct CettaLibraryContext *context, struct Space *space,
        Arena *arena, Atom *head, Atom **args, uint32_t count, CettaCallOutcome *out) {
    (void)context; (void)space;
    if (!head || head->kind != ATOM_SYMBOL) return false;
    const char *name = atom_name_cstr(head);
    if (!strcmp(name, "work:source-epoch") && count == 1u) {
        *out = cetta_call_completed_value(source_view(arena, space, args[0], NULL, false));
        return true;
    }
    if (!strcmp(name, "work:source-status") && count == 2u) {
        Atom *expected = args[1];
        bool require = expected && expected->kind == ATOM_EXPR && expected->expr.len == 2u &&
                       atom_is_symbol(expected->expr.elems[0], "Work:Require");
        if (require) expected = expected->expr.elems[1];
        *out = cetta_call_completed_value(source_view(arena, space, args[0], expected, require));
        return true;
    }
    if (strcmp(name, "work:epoch") || count != 1u) return false;
    Atom *epoch = eval_current_work_epoch(arena, args[0]);
    if (!epoch) epoch = atom_expr2(arena, atom_symbol(arena, "Work:Fault"), atom_symbol(arena, "Released"));
    *out = cetta_call_completed_value(epoch);
    return true;
}

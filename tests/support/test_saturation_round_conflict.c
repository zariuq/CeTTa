/* A host edit between proposal and publication invalidates the whole round. */
#ifdef NDEBUG
#undef NDEBUG
#endif
#include "exec_saturation.h"
#include "parser.h"
#include "runtime_names.h"
#include "term_universe.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>

static unsigned checks;
static Atom *intervening;

static Atom *check_write(Arena *answers, Space *space, Atom *call, Atom *fact) {
    (void)answers; (void)call; (void)fact;
    if (++checks == 2 && intervening) space_add(space, intervening);
    return NULL;
}

int main(void) {
    CettaNameDomain names;
    cetta_name_domain_init(&names);
    CettaNameContext previous = cetta_name_context_current();
    CettaNameContext context = cetta_name_domain_context(&names);
    cetta_name_context_install(&context);
    Arena arena;
    arena_init_detached(&arena);
    TermUniverse universe;
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &arena);
    Space facts;
    space_init_with_universe(&facts, &universe);
    Atom **forms = NULL;
    assert(parse_metta_text("((rule start (make (first)) (make (second)))) "
                            "(external) (first) (second)", &arena, &forms) == 4);
    intervening = forms[1];
    Atom *result = cetta_transform_saturate(&arena, &facts, forms[0], forms[0], 1, check_write);
    assert(checks == 2 && atom_is_error(result) && atom_is_symbol(result->expr.elems[2], "StaleSpace"));
    assert(space_length64(&facts) == 1 && atom_eq(space_get_at64(&facts, 0), forms[1]));
    /* A fresh call sees the edit and may now publish both proposals. */
    intervening = NULL;
    checks = 0;
    result = cetta_transform_saturate(&arena, &facts, forms[0], forms[0], 2, check_write);
    assert(checks == 2 && atom_is_symbol(result, "complete"));
    assert(space_length64(&facts) == 3 && space_contains_for_add_nodup(&facts, forms[2]) &&
           space_contains_for_add_nodup(&facts, forms[3]));
    free(forms);
    space_free(&facts);
    term_universe_free(&universe);
    arena_free(&arena);
    cetta_name_context_install(&previous);
    cetta_name_domain_free(&names);
    puts("PASS: stale closure round preserves the intervening edit and publishes no prefix");
    return 0;
}

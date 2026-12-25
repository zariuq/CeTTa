/* Two threads at the record of one space that ends.  The first ends spaces that no
 * atom names any more, at a safe point.  Each time that it gives a mutex back, the
 * second works through the spaces that were let go of, as a thread does at the end of
 * its work.  Here it always comes at one chosen moment, and one after another every
 * moment is chosen.
 *
 * What is freed is overwritten first, so whoever still reads a record that the other
 * thread has freed falls. */
#include "eval.h"
#include "symbol.h"

#include <assert.h>
#include <malloc.h>
#include <pthread.h>
#include <stdio.h>
#include <string.h>

int __real_pthread_mutex_unlock(pthread_mutex_t *mutex);
void __real_free(void *block);

static pthread_t first;
static bool watched;            /* the first thread is at its safe point, */
static unsigned given_back;     /* where it has given back so many mutexes, */
static unsigned chosen;         /* and the second comes after this one */

static void *work_through(void *context) {
    (void)context;
    eval_release_temporary_spaces();
    return NULL;
}

static void second_comes(void) {
    pthread_t second;
    assert(pthread_create(&second, NULL, work_through, NULL) == 0);
    assert(pthread_join(second, NULL) == 0);
}

int __wrap_pthread_mutex_unlock(pthread_mutex_t *mutex) {
    int result = __real_pthread_mutex_unlock(mutex);
    if (watched && pthread_equal(pthread_self(), first) && given_back++ == chosen) {
        watched = false;
        second_comes();
    }
    return result;
}

void __wrap_free(void *block) {
    if (block)
        memset(block, 0xa5, malloc_usable_size(block));
    __real_free(block);
}

/* A space of an evaluation that names it no more. */
static void make_and_drop(Space *program) {
    Arena making;
    arena_init_detached(&making);
    Atom *made = eval_new_managed_space(program, &making);
    assert(made && made->kind == ATOM_GROUNDED && made->ground.gkind == GV_SPACE);
    assert(space_admit_atom(made->ground.ptr, &making, atom_symbol(&making, "row")));
    arena_free(&making);
}

int main(void) {
    SymbolTable symbols;
    VarInternTable variables;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    var_intern_init(&variables);
    g_symbols = &symbols;
    g_var_intern = &variables;
    g_hashcons = NULL;
    eval_set_library_context(NULL);
    Arena persistent;
    arena_init_detached(&persistent);
    TermUniverse universe;
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    Space root;
    space_init_with_universe(&root, &universe);
    first = pthread_self();

    unsigned moments = 0u;
    for (chosen = 0u;; chosen++) {
        for (unsigned i = 0u; i < 3u; i++)
            make_and_drop(&root);
        given_back = 0u;
        watched = true;
        assert(space_reclaim_unheld());
        bool came = !watched;
        watched = false;
        assert(space_reclaim_unheld());
        if (!came)
            break;
        moments++;
    }
    assert(moments > 3u);

    space_free(&root);
    term_universe_free(&universe);
    arena_free(&persistent);
    var_intern_free(&variables);
    symbol_table_free(&symbols);
    g_var_intern = NULL;
    g_symbols = NULL;
    printf("PASS: a second thread works through the released spaces at each of the %u moments "
           "at which the first, ending them, gives a mutex back\n", moments);
    return 0;
}

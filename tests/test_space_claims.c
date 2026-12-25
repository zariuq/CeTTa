/* What one who has acted outside keeps, and a rule that wants it.  The first thread
 * keeps a job, and then does so no longer, in one of the ways there are.  Each time that
 * it gives back a lock meanwhile, the second gives the rule a turn, which looks for the
 * job.  Here that always comes at one chosen moment, and one after another every moment
 * is chosen.
 *
 * Whenever the rule finds the job kept, it is told once that is over. */
#include "eval.h"
#include "space_look.h"
#include "symbol.h"

#include <assert.h>
#include <pthread.h>
#include <stdio.h>
#include <string.h>

void __real_cetta_leaf_section_leave(CettaLeafSection *section);

static pthread_t first;
static bool watched;            /* the first thread lets go of the job, */
static unsigned given_back;     /* where it has given back so many locks, */
static unsigned chosen;         /* and the second comes after this one */

static Space desk;
static Atom *job, *other_job;
static CettaLook look;          /* the rule's */
static CettaLook *looks = &look; /* that of the rule which has its turn */
static bool kept;               /* it has found the job so */
static char rules[3];
static struct WaitingRule *ready[4]; /* those told, as they were */
static unsigned told;

/* The rule is ready for another turn, which it has when somebody has time. */
void __wrap_waiting_rule_wake(struct WaitingRule *woken) {
    assert(told < 4u);
    ready[told++] = woken;
}

static CettaMatchStands stands(Atom *what) {
    CettaClaim *turn = NULL;
    space_claim_change(&turn, &desk, what, true);
    CettaMatchStands found = space_claim_match(turn, false, looks);
    space_claim_end(&turn);
    return found;
}

static void *look_for_the_job(void *context) {
    (void)context;
    cetta_shared_transition_scope_enter();
    kept = stands(job) == CETTA_MATCH_KEPT;
    cetta_shared_transition_scope_leave();
    return NULL;
}

static void second_comes(void *(*does)(void *)) {
    pthread_t second;
    assert(pthread_create(&second, NULL, does, NULL) == 0);
    assert(pthread_join(second, NULL) == 0);
}

void __wrap_cetta_leaf_section_leave(CettaLeafSection *section) {
    __real_cetta_leaf_section_leave(section);
    if (watched && pthread_equal(pthread_self(), first) && given_back++ == chosen) {
        watched = false;
        second_comes(look_for_the_job);
    }
}

static CettaClaim *who_keeps(Atom *what) {
    CettaClaim *keeper = NULL;
    space_claim_change(&keeper, &desk, what, true);
    assert(space_claim_act(keeper, NULL));
    return keeper;
}

typedef enum {
    ITS_STEP_IS_OVER, IT_IS_LAID_ASIDE, IT_BEGINS_AGAIN, IT_WAS_PART_OF_ANOTHER, WAYS
} Way;

/* KEEPER keeps the job no longer.  Its step has not acted after all where it begins
 * again. */
static void let_go(CettaClaim **keeper, Way way) {
    CettaLook lost = {.began = 1u};
    if (way == ITS_STEP_IS_OVER) {
        space_claim_end(keeper);
    } else if (way == IT_IS_LAID_ASIDE) {
        space_claim_aside(*keeper, true);
    } else if (way == IT_BEGINS_AGAIN) {
        assert(space_claim_again(keeper, &lost, false));
    } else {
        CettaClaim *around = NULL;
        space_claim_change(&around, &desk, other_job, false);
        assert(space_claim_wait(around, NULL));
        space_claim_take_over(&around, keeper);
        assert(told == 0u);
        space_claim_end(&around);
    }
}

/* What the rule has asked is over, and it has another turn. */
static void next_turn(void) {
    space_look_end(&look);
    look = (CettaLook){.thread = &look, .rule = (struct WaitingRule *)&rules[0]};
    kept = false;
    told = 0u;
}

static void *look_for_both(void *context) {
    (void)look_for_the_job(context);
    cetta_shared_transition_scope_enter();
    kept = kept && stands(other_job) == CETTA_MATCH_KEPT;
    cetta_shared_transition_scope_leave();
    return NULL;
}

/* A question of the rule has acted, and it is no. */
static void *look_and_act(void *context) {
    (void)look_for_the_job(context);
    cetta_shared_transition_scope_enter();
    CettaClaim *own = who_keeps(other_job);
    assert(stands(other_job) == CETTA_MATCH_FREE);
    space_claim_end(&own);
    cetta_shared_transition_scope_leave();
    return NULL;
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
    space_init_with_universe(&desk, &universe);
    job = atom_symbol(&persistent, "job");
    other_job = atom_symbol(&persistent, "other-job");
    first = pthread_self();
    cetta_shared_transition_scope_enter();

    unsigned moments = 0u;
    for (Way way = 0; way < WAYS; way++) {
        /* It has looked before.  Nobody else tells it, nor what itself keeps meanwhile. */
        next_turn();
        CettaClaim *keeper = who_keeps(job), *other = who_keeps(other_job);
        second_comes(look_for_the_job);
        assert(kept && !space_look_told(&look));
        space_claim_end(&other);
        second_comes(look_and_act);
        assert(kept && !space_look_told(&look));
        let_go(&keeper, way);
        assert(space_look_told(&look));
        next_turn();
        second_comes(look_for_the_job);
        assert(!kept);
        space_claim_end(&keeper);
        /* It wants what two keep, and is told of the first that ends. */
        for (unsigned ends = 0u; ends < 2u; ends++) {
            next_turn();
            CettaClaim *two[2] = {who_keeps(job), who_keeps(other_job)};
            second_comes(look_for_both);
            assert(kept && told == 0u);
            let_go(&two[ends], way);
            assert(told == 1u);
            space_claim_end(&two[0]);
            space_claim_end(&two[1]);
        }
        /* It looks meanwhile. */
        for (chosen = 0u;; chosen++) {
            next_turn();
            keeper = who_keeps(job);
            given_back = 0u;
            watched = true;
            let_go(&keeper, way);
            bool came = !watched;
            watched = false;
            assert(!kept || space_look_told(&look));
            space_claim_end(&keeper);
            if (!came)
                break;
            moments++;
        }
    }
    /* Of three who have found it so, one is gone.  The others are told as they came. */
    for (unsigned each = 0u; each < 6u; each++) {
        const unsigned gone = each % 3u;
        CettaLook three[3];
        CettaClaim *keeper = who_keeps(job);
        for (unsigned i = 0u; i < 3u; i++) {
            next_turn();
            three[i] = look;
            three[i].rule = (struct WaitingRule *)&rules[i];
            looks = &three[i];
            second_comes(look_for_the_job);
            assert(kept);
        }
        looks = &look;
        space_look_end(&three[gone]);
        memset(&three[gone], 0xa5, sizeof(three[gone]));
        let_go(&keeper, each < 3u ? ITS_STEP_IS_OVER : IT_WAS_PART_OF_ANOTHER);
        assert(told == 2u && (char *)ready[0] == &rules[gone == 0u] &&
               (char *)ready[1] == &rules[gone == 2u ? 1 : 2]);
        for (unsigned i = 0u; i < 3u; i++)
            if (i != gone)
                space_look_end(&three[i]);
    }
    next_turn();
    space_look_end(&look);
    assert(moments >= WAYS && !space_claims_any());

    cetta_shared_transition_scope_leave();
    space_free(&desk);
    term_universe_free(&universe);
    arena_free(&persistent);
    var_intern_free(&variables);
    symbol_table_free(&symbols);
    g_var_intern = NULL;
    g_symbols = NULL;
    printf("PASS: a rule that finds a job kept is told once that is over, whichever of %u "
           "moments it looks at\n", moments);
    return 0;
}

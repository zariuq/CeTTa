#ifndef CETTA_TCALC_BINDER_H
#define CETTA_TCALC_BINDER_H

#include "tcalc_core.h"

/* Binding operations have a distinct head kind. The table of a compiled
 * rule image uses the equivalent integers instead. */
typedef enum {
    TC_SYNTAX = 0,
    TC_BINDER_LAMBDA = -1,
    TC_BINDER_INDEX = -2,
    TC_BINDER_NAME = -3,
    TC_BINDER_APPLY = -4,
    TC_BINDER_BUILD_APPLY = -5,
    TC_BINDER_BUILD_FRESH = -6,
    TC_BINDER_TEXT = -7,
    TC_BINDER_QUOTE = -8,
    TC_BINDER_DROP = -9
} TcBinderTag;

/* These two unary constructors cancel in either order. Unlike a symbol
 * in field zero of a tuple they cannot be supplied by substitution. */
static inline TcBinderTag tc_inverse_tag(int64_t tag) {
    return tag == TC_BINDER_QUOTE ? TC_BINDER_DROP :
           tag == TC_BINDER_DROP ? TC_BINDER_QUOTE : TC_SYNTAX;
}

/* A literal @tuple head must be protected by the tuple notation itself.
 * Literal @ and * in pairs use the ordinary symbol escape. */
bool tc_tuple_escape(const TcTerms *terms, TcTerm term);

TcSpelling tc_spelling(const TcTerms *terms, TcTerm term);
TcSpelling tc_spell_child(const TcTerms *terms, TcSpelling parent, uint32_t position);
TcSpelling tc_spelling_parameters(TcTerms *terms, TcTerm source, TcSpelling names);
TcSpelling tc_spelling_instance(TcTerms *terms, TcSpelling formal, TcSpelling actual, TcSpelling result);
TcSpelling tc_spell(TcTerms *terms, TcTerm term, const char *label, size_t length,
                    const TcSpelling *children, uint32_t count);
void tc_remember_spelling(TcTerms *terms, TcTerm term, TcSpelling spelling);
TcSpelling tc_spell_cons(TcTerms *terms, TcSpelling list, uint32_t key, TcSpelling value);
TcSpelling tc_spell_get(const TcTerms *terms, TcSpelling list, uint32_t key, uint32_t copy,
                        TcSpelling fallback);
TcSpelling tc_spell_remove(TcTerms *terms, TcSpelling list, const uint64_t *gone, size_t count);
TcSpelling tc_spell_renumber(TcTerms *terms, TcSpelling list, const TcTerm *before,
                             const uint32_t *order, const TcTerm *after, uint32_t count);
TcSpelling tc_program_spellings(const TcProgram *program);
void tc_rule_spellings(TcProgram *program, TcSpelling products);
void tc_rule_surroundings(TcProgram *program, uint32_t count, TcSpelling products);
bool tc_add_occurrence(TcProgram *program, TcTerm term, TcSpelling spelling);
TcSpelling tc_listed_spellings(const TcTerms *terms, const TcOutcomes *output, size_t i, bool ambiguous);
TcSpelling tc_product_spelling(TcTerms *terms, const TcTerm *patterns, const uint64_t *selection,
                               uint32_t count, uint32_t locals, TcSpelling state, TcTerm pattern,
                               TcSpelling spelling, TcTerm closed, TcTerm made, TcSpelling ports,
                               const TcTerm *views, uint32_t surrounding);
TcOutcomes *tc_successors_of(TcProgram *program, const TcInterpretation *how, const TcProgram *state);
TcSpelling tc_spell_plug(TcTerms *terms, TcSpelling parent, uint32_t place, TcTerm result,
                         TcSpelling child);
TcSpelling tc_spell_like(TcTerms *terms, TcTerm target, TcSpelling spelling,
                         const TcSpelling *children, uint32_t n);
void tc_print_spelling(const TcTerms *terms, TcTerm term, TcSpelling spelling, FILE *out);

/* Display information for one checked instance. Its inputs are
 * occurrences. Neither matching nor conversion observes these labels. */
typedef struct {
    uint32_t size;
    struct NameOrigin *entry;
    uint32_t first_name, fresh;
    bool abstract;
} TcDisplayBindings;

bool tc_display_bindings(TcDisplayBindings *bindings, uint32_t size, uint32_t first_name, uint32_t fresh);
void tc_display_local(TcDisplayBindings *bindings, uint32_t slot, TcTerm value, TcSpelling spelling);
void tc_display_bind(TcTerms *terms, TcDisplayBindings *bindings, TcTerm pattern, TcTerm actual,
                     TcSpelling spelling);
TcSpelling tc_display_instance(TcTerms *terms, const TcDisplayBindings *bindings, TcTerm pattern,
                               TcSpelling names, TcTerm actual);

typedef struct TcBinder TcBinder;

TcBinder *tc_binder_new(TcTerms *terms);
void tc_binder_free(TcBinder *binder);
void tc_binder_forget_recycled(TcBinder *binder);
void tc_terms_reset_binder(TcTerms *terms);
/* Strip leading binary applications of the given tag, returning the
 * function and the number of peeled arguments. */
TcTerm tc_binder_spine(TcBinder *binder, TcTerm tag, TcTerm call, uint32_t *argc);
TcBinderTag tc_binder_tag(const TcTerms *terms, TcTerm value);
TcTerm tc_binder_term(TcTerms *terms, TcBinderTag tag, const TcTerm *args, uint32_t count);
TcTerm tc_binding_form(TcTerms *terms, TcBinderTag tag, const TcTerm *args, uint32_t count);

/* Capture an opened subject over distinct fresh parameters, outermost first.
 * Zero means the subject or the application spine could not be closed. */
TcTerm tc_binder_capture(TcTerms *terms, const TcTerm *names, uint32_t count, TcTerm subject);
/* Capture distinct names in opening order. Domain i lives under
 * names[0..i), and an optional result under all count names. Return
 * the bodies without lambda wrappers. The caller owns disjoint,
 * stable arrays and can omit either domains or result. A prefix of
 * length zero leaves the corresponding body alone. On failure none
 * of the proposed bodies may be used. */
bool tc_binder_capture_prefixes(TcTerms *terms, const TcTerm *names, uint32_t count,
                                TcTerm *domains, TcTerm *result);
/* The function whose value at a closed argument, which may be a compound
 * term, is the closed subject: every occurrence becomes the parameter. */
TcTerm tc_binder_abstract(TcTerms *terms, TcTerm argument, TcTerm subject);
/* The same for one unit for each part that is visited at a depth. Zero, with
 * no unit left, if there were too few. */
TcTerm tc_binder_abstract_within(TcTerms *terms, TcTerm argument, TcTerm subject, uint64_t *remaining);
/* Invert scoped applications against a rigid value. False leaves the
 * source allowance intact and asks the caller for general unification. */
bool tc_binder_solve_pattern(TcTerms *terms, TcTerm pattern, TcTerm subject,
                             uint32_t unknowns, TcTerm *values, uint64_t *fuel);
/* A ground term independent of surrounding indices and private openings. */
TcDecision tc_locally_closed(TcTerms *terms, TcTerm term);
/* Whether nothing is left to compute in a closed term: it has no application
 * and no text. Two such terms are equal only if they are one term. */
bool tc_fixed_form(TcTerms *terms, TcTerm term);
/* The value of a closed term in which nothing but applications can be left to
 * compute, for one unit each. DECLINED for any other term. */
TcDecision tc_closed_value(TcTerms *terms, TcTerm term, TcTerm *value, uint64_t *remaining);
/* Also accepts an instance over the state's unknowns. The caller has
 * substituted every rule local. Rigid names are atoms in this frame.
 * Loose indices, text and template marks go to the general solver. */
TcDecision tc_frame_value(TcTerms *terms, TcTerm term, TcTerm *value, uint64_t *remaining);
/* The binders around a ground term to which its indices refer. They are among
 * the *range innermost ones, and the one with the number i, from zero on, is
 * among them only if bit i modulo 32 of *slots is set. False when the table
 * does not know them, or when a mark of a builder is in the term. */
bool tc_loose_indices(const TcTerms *terms, TcTerm term, uint32_t *range, uint32_t *slots);
/* Whether each index of the term has its binder in it or among so many around it. */
bool tc_indices_within(TcTerms *terms, TcTerm term, uint64_t binders);
TcTerm tc_binder_shift(TcBinder *binder, TcTerm value, uint32_t amount);
/* Optional read-only inverse of a recent lift at cutoff zero. The
 * binder and terms must share a live view. A hit returns a source ID
 * and writes a positive distance to amount. Zero leaves amount alone.
 * The ID belongs to this epoch only. Check the forward shift before
 * using this hint as evidence for another operation. */
TcTerm tc_binder_shift_origin(const TcBinder *binder, const TcTerms *terms,
                              TcTerm result, uint32_t *amount);
/* The body with its nearest index replaced. An argument that could not be
 * made (zero) gives zero, also where the body does not use it. */
TcTerm tc_binder_substitute(TcBinder *binder, TcTerm body, TcTerm argument);
TcTerm tc_open_abstraction(TcTerms *terms, TcTerm abstraction, TcTerm argument);
/* Remove the binder at index; argument is written outside that binder. */
TcTerm tc_binder_substitute_at(TcBinder *binder, TcTerm body, uint32_t index, TcTerm argument);
typedef struct {
    TcTerm body;
    const TcTerm *arguments;
    uint32_t count;
} TcBinderInstance;

/* A suspended term captures a lexical environment. Slot numbers start
 * at one. Zero is the surrounding context. Both links of a binding
 * point to older slots, and each has a different purpose: the saved
 * argument's environment, and the rest of the receiving environment. */
typedef struct { TcTerm code; uint32_t scope; } TcDelayedTerm;
typedef struct { TcDelayedTerm argument; uint32_t outer; } TcDelayedBinding;

/* Compute a batch of concrete terms. Resolve only referenced slots.
 * The bounded evaluator declines malformed or overlarge environments.
 * On failure none of the proposed answers may be used. */
bool tc_binder_delayed(TcBinder *, const TcDelayedBinding *, uint32_t count,
                       const TcDelayedTerm *, TcTerm *answers, size_t roots);

/* A positive answer certifies identical simultaneous substitutions.
 * A negative answer is inconclusive and calls for ordinary readback. */
bool tc_binder_images_agree(TcBinder *, TcBinderInstance, TcBinderInstance);
/* A delayed closure place: substitute arguments[0..count-1] at binder depth
 * `cut` inside `body`, then lift free indices >= `cut` by `lift`. */
typedef struct {
    TcTerm body;
    const TcTerm *arguments;
    uint32_t count;
    uint32_t cut;
    uint32_t lift;
} TcBinderPlace;
/* Certify that two delayed closure places evaluate to the exact same term
 * without allocating intermediate nodes. False is conservative. */
bool tc_binder_places_agree(TcBinder *, TcBinderPlace, TcBinderPlace);
/* Same contract as tc_binder_places_agree for callers whose place bodies and
 * argument arrays are already validated live nodes in binder->terms. */
bool tc_binder_places_agree_live(TcBinder *, TcBinderPlace, TcBinderPlace);
/* Materialize a delayed closure place into a concrete term in the pool. */
TcTerm tc_binder_materialize_place(TcBinder *, TcBinderPlace);
/* Simultaneous substitution with a candidate image. Return it only
 * after establishing equality, otherwise compute the ordinary image. */
TcTerm tc_binder_readback(TcBinder *, TcBinderInstance, TcTerm candidate);
/* The arguments are consecutive fields of a stored expression.
 * They stay in application order, starting at first. */
TcTerm tc_binder_readback_fields(TcBinder *, TcTerm body, TcTerm tuple,
                                 uint32_t first, uint32_t count, TcTerm candidate);
/* Read only the arguments requested by the body. Positions are
 * outermost first in [0,count). Each read returns the same nonzero
 * term at that position, or zero on failure. Reads may intern terms
 * in this pool, but must not collect, change the view, reenter the
 * binder, or depend on the order or number of requests. The caller
 * keeps the view alive through return, including across relocation. */
typedef TcTerm (*TcBinderReadArgument)(const void *view, uint32_t position);
TcTerm tc_binder_readback_projection(TcBinder *, TcTerm body, uint32_t count,
                                     TcBinderReadArgument read, const void *view);
/* The same ordered row can represent a complete scope. Every loose
 * index must then have an image. An index past the row declines the
 * substitution. Failure to supply a requested live entry reports
 * TC_DECIDED_NO_MEMORY. The result pointer must be non-null.
 * On admission of well-formed syntax, the set of requested positions
 * is exactly {count - 1 - i | i occurs loose in the original body}.
 * This holds even if some images agree or leave the body unchanged.
 * Discard partial answers and observations on failure. */
TcDecision tc_binder_substitute_projection(TcBinder *, TcTerm body, uint32_t count,
                                           TcBinderReadArgument read, const void *view,
                                           TcTerm *result);

/* Remove count consecutive binders. Arguments are in application order
 * (outermost first) and live in the surrounding scope. Free references
 * beyond the removed binders keep referring to that surrounding scope. */
TcTerm tc_binder_instantiate(TcBinder *binder, TcTerm body, const TcTerm *args, uint32_t count);
/* Same contract as tc_binder_instantiate for callers whose argument array
 * args[0..count-1] is already validated non-zero, avoiding an O(count) zero
 * scan before readback trims to body's loose-index range. */
TcTerm tc_binder_instantiate_live(TcBinder *binder, TcTerm body, const TcTerm *args, uint32_t count);

typedef struct {
    uint32_t index;
    TcTerm value;
} TcBinderImage;

/* Simultaneous substitution on the free indices of body. The first
 * occurrence of an index supplies its image in the target scope. An
 * index with no image makes the substitution undefined. The caller
 * keeps the row and its values valid through return. */
TcDecision tc_binder_substitute_scope(TcBinder *binder, TcTerm body, const TcBinderImage *image,
                                      uint32_t count, TcTerm *result);
TcTerm tc_binder_append(TcBinder *binder, TcTerm function, TcTerm spine, uint32_t first);
/* A conservative check on one operand of a visible syntactic prefix.
 * A caller that also computes the residual after each opening must
 * separately rule out intervening applications and builders. */
bool tc_binder_prefix_argument(const TcTerms *terms, TcTerm value);
/* Open a visible prefix in application order, without computing
 * applications exposed by substitution. The caller advances by *used,
 * which can be smaller than count. A non-abstraction is returned
 * unchanged with zero arguments used. Invalid slices and failed edits
 * return zero. The caller supplies live arguments and a non-null used.
 * Keep an argument array stable during the call, or pass its stored
 * expression and first field when the backing store can move. */
TcTerm tc_binder_open_arguments(TcBinder *binder, TcTerm function, const TcTerm *args,
                                uint32_t count, uint32_t *used);
TcTerm tc_binder_open_fields(TcBinder *binder, TcTerm function, TcTerm tuple,
                             uint32_t first, uint32_t count, uint32_t *used);
/* Apply all arguments, computing exposed applications and retaining
 * any pending tail. The caller keeps args stable through the call. */
TcTerm tc_binder_apply(TcBinder *binder, TcTerm function, const TcTerm *args, uint32_t count);
TcTerm tc_binder_make(TcBinder *binder, TcTerm closed_template, uint64_t first_fresh, uint32_t fresh);
/* The term without applied abstractions: each of them is computed, for one
 * unit, and interrupted without one. An application has all its arguments then,
 * at least one, and a function that is no application itself. */
TcDecision tc_binder_compute(TcBinder *binder, TcTerm term, uint64_t *remaining, TcTerm *computed);

#endif

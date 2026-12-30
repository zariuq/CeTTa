/* Dedukti's logic, the lambda-Pi calculus modulo rewriting, on the shared
 * term store. Its definition is langdef/dedukti/DeduktiLogic.module.
 *
 * A term holds its variables as indices, and a binder holds its body in the
 * binding form of the store, so that substitution and sharing are the
 * store's. What a term computes to depends on the term alone: a file has no
 * definitions that hold only below a binder. So a result is remembered for
 * the term, whatever context it was met in. */
#ifndef CETTA_DK_KERNEL_H
#define CETTA_DK_KERNEL_H

#include "native/tcalc/tcalc_binder.h"
#include "native/tcalc/tcalc_cursor.h"
#include "native/tcalc/tcalc_term_memo.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef TcTerm DkTerm;

typedef enum {
    DK_NONE, DK_VAR, DK_TYPE, DK_KIND, DK_CONST, DK_APP, DK_LAM, DK_PI, DK_SCOPE, DK_TAGS
} DkTag;

/* What is known of an answer. Only a refusal says that something is wrong. */
typedef enum {
    DK_ACCEPTED,
    DK_REFUSED,
    DK_UNDECIDED,  /* no search found an answer */
    DK_LIMIT,      /* work, memory or depth ran out */
    DK_MISSING,    /* a module that the file needs is not there */
    DK_UNREAD      /* the file itself cannot be read */
} DkStatus;

/* DK_STATIC never computes. DK_DEFINABLE can have a value and rules. The
 * value of a theorem is checked and then forgotten. */
typedef enum { DK_STATIC, DK_DEFINABLE, DK_INJECTIVE } DkStanding;

typedef struct DkRule DkRule;

typedef struct {
    DkTerm module, name, type, value;
    uint32_t needs;                 /* it has the value only with so many arguments */
    DkStanding standing;
    bool hidden;                    /* only its own module may use it */
    DkRule *rules, *last;           /* in the order of the file */
    /* If all rules look first at the same argument, and ask for a head there,
     * this is its number from one on. Then a call goes to the rules for its head. */
    uint32_t column;
    bool mixed;                     /* they do not */
    /* c a b is c b a, and c (c a b) d is c a (c b d). With a unit c a u is a. */
    bool ac;
    DkTerm unit;
} DkSymbol;

/* What terms compute to and which are the same. It holds for one set of rules. */
typedef struct {
    TcStampedMemo weak;             /* term -> its weak head normal form */
    TcStampedMemo normal;           /* term -> its normal form */
    TcStampedMemo compared;         /* two terms -> DK_SAME, DK_APART or DK_SAME_BY_CHOICE */
    TcTermMemo inferred;            /* context and term -> type */
    TcTermMemo completed;           /* and the term with all its parts, if it was without some */
} DkKnown;

/* What a check can ask for besides the logic itself. */
typedef struct {
    bool eta;                       /* x => f x is f */
    bool typed_left;                /* a rule is refused if its left side cannot have a type */
    bool checked_guards;            /* where a rule fits and t is not in a place {t}, the file is refused */
    bool first_root;                /* of the rules for a constant without arguments only the first one counts */
} DkProfile;

typedef struct DkKernel {
    DkProfile profile;
    TcTerms *terms;
    TcBinder *binder;
    DkTerm type, kind, nil;
    DkSymbol *symbols;
    uint32_t count, room;
    TcTermMemo named;               /* module and name -> symbol + 1 */
    DkKnown known;
    /* Where several rules fit a term, the first one of the file fires. If
     * they contradict each other, a term is the same as each of their
     * results. So before two terms are said to differ, all results are
     * tried in EVERY_WAY. CHOICES says which one is taken each time, first
     * for the outermost question and then for those inside. */
    bool every_way;
    struct DkChoice { uint32_t taken, of; } *choices;
    uint32_t choice_count, choice_room, choice_at;
    bool chosen;                    /* a choice was made for the question at hand */
    bool perhaps;                   /* two terms were taken for the same that are it by a choice only */
    bool compete;                   /* two rules fitted one term, since the last rule came */
    bool strict;                    /* only what is the same without a choice counts as one result */
    TcTermMemo results_of;          /* a term -> where its results stand in every way */
    DkTerm *results;                /* their number and then the results themselves */
    size_t result_count, result_room;
    DkKnown other;                  /* what is known in the way that is not used now */
    enum { DK_NOT_ASKED, DK_NO_OVERLAP, DK_OVERLAP } overlap;
    DkRule **numbered;              /* all rules */
    uint32_t rule_count, rule_room;
    TcTermMemo first_rule, last_rule;  /* symbol and head -> the number of a rule, from one on */
    /* While a rule is checked, its variables are constants of this module, and
     * the facts of its left side hold: an equation says what a term becomes. */
    DkTerm rule_module;
    DkSymbol *variables;
    uint32_t variable_count;
    const DkTerm *guards;           /* what its places {t} ask for, or zero for each other variable */
    TcTermMemo facts;
    DkTerm *stack;                  /* arguments of the calls being computed */
    size_t top, stack_room;
    uint64_t work, limit;
    uintptr_t anchor;
    size_t depth;                   /* bytes of stack that may be used */
    DkStatus status;
    char why[240];
} DkKernel;

enum { DK_SAME = 1, DK_APART, DK_SAME_BY_CHOICE };

bool dk_open(DkKernel *k, uint64_t limit);
void dk_close(DkKernel *k);
/* Keeps the first reason, and answers false. */
bool dk_fail(DkKernel *k, DkStatus status, const char *format, ...)
    __attribute__((format(printf, 3, 4)));

/* The labels are the first terms of a kernel, in the order of the tags. */
static inline DkTag dk_tag(const DkKernel *k, DkTerm t) {
    DkTerm label = tc_first_item(k->terms, t);
    return label < DK_TAGS ? (DkTag)label : DK_NONE;
}
static inline DkTerm dk_part(const DkKernel *k, DkTerm t, uint32_t i) { return tc_item_at(k->terms, t, i); }
static inline DkTerm dk_body(const DkKernel *k, DkTerm binder) { return dk_part(k, dk_part(k, binder, 2), 1); }
static inline uint32_t dk_index(const DkKernel *k, DkTerm variable) {
    return (uint32_t)tc_scalar_at(k->terms, dk_part(k, variable, 1));
}
DkTerm dk_var(DkKernel *k, uint32_t index);
DkTerm dk_const(DkKernel *k, DkTerm module, DkTerm name);
DkTerm dk_app(DkKernel *k, DkTerm f, DkTerm x);
/* A function may come without the type of its argument: then it is zero. */
DkTerm dk_lam(DkKernel *k, DkTerm domain, DkTerm body);
DkTerm dk_pi(DkKernel *k, DkTerm domain, DkTerm body);
DkTerm dk_extend(DkKernel *k, DkTerm context, DkTerm type);

const DkSymbol *dk_find(const DkKernel *k, DkTerm module, DkTerm name);
/* The entries of a file. Each is checked, and only then the later ones see it. */
bool dk_declare(DkKernel *k, DkSymbol symbol);
bool dk_define(DkKernel *k, DkSymbol symbol, bool theorem);
/* A symbol for sums. Its type is that of the parts, and it can have a unit. */
bool dk_declare_sum(DkKernel *k, DkSymbol symbol);

DkTerm dk_weak(DkKernel *k, DkTerm t);
/* The same for a part of a sum. If it becomes a sum of this symbol, too, it
 * stays as it is then: the larger one around it has the same rules. */
DkTerm dk_weak_part(DkKernel *k, DkTerm t, const DkSymbol *sum);
DkTerm dk_normal(DkKernel *k, DkTerm t);
bool dk_same(DkKernel *k, DkTerm a, DkTerm b);
/* The same, by any rules. */
bool dk_equal(DkKernel *k, DkTerm a, DkTerm b);
/* One step at the head of a term, or the term itself if there is none. */
DkTerm dk_step(DkKernel *k, DkTerm t);
/* The term as a product, or zero if it is none. */
DkTerm dk_product(DkKernel *k, DkTerm t);
/* A function in a file can leave out the type of its argument. After these
 * checks the term has it. */
DkTerm dk_infer(DkKernel *k, DkTerm context, DkTerm *t);
bool dk_has_type(DkKernel *k, DkTerm context, DkTerm *t, DkTerm type);
/* Whether the term is a type or a kind of types. */
bool dk_is_sorted(DkKernel *k, DkTerm context, DkTerm *t);
DkTerm dk_type_of_variable(DkKernel *k, DkTerm context, uint32_t index);
/* The body with these arguments, the outermost first, for its binders. */
DkTerm dk_instantiate(DkKernel *k, DkTerm body, const DkTerm *arguments, uint32_t count);
/* Whether the term mentions the I-th of the variables bound around it. */
bool dk_has_index(DkKernel *k, DkTerm t, uint32_t i);
/* The term below COUNT more binders. */
DkTerm dk_shift(DkKernel *k, DkTerm t, uint32_t count);
/* T stands below DEPTH binders. The function that gives it for the bound
 * ones among them, or zero if it mentions another one. */
DkTerm dk_function_of(DkKernel *k, DkTerm t, uint32_t depth, const uint32_t *bound, uint32_t count);
/* The same, where computing can make another variable disappear. */
DkTerm dk_value_of(DkKernel *k, DkTerm t, uint32_t depth, const uint32_t *bound, uint32_t count);
/* The function at its call, and the number of its arguments. */
DkTerm dk_head(const DkKernel *k, DkTerm t, uint32_t *arguments);
bool dk_tick(DkKernel *k);
bool dk_push(DkKernel *k, DkTerm t);
void dk_forget(DkKnown *known);
void dk_forget_results(DkKernel *k);
/* After this nothing is known of what terms compute to. */
void dk_compute_anew(DkKernel *k);

/* ---- Rewrite rules ----
 * The left side of a rule as the file has it. */
typedef enum {
    DK_P_CALL,      /* a constant, or a variable bound in the pattern, and its arguments */
    DK_P_PLACE,     /* a variable of the rule at bound variables. A place without a name has its own */
    DK_P_GUARD,     /* {t}: what stands here has to be t */
    DK_P_FUNCTION,  /* x => p */
    DK_P_SUM        /* the parts of a sum, in any order. Only a rule has this, not the file */
} DkPlace;

typedef struct DkPattern {
    DkPlace kind;
    DkTerm head;                    /* of a call; its variable has the index at this depth */
    uint32_t slot;                  /* of a place or a guard */
    uint32_t count;
    uint32_t more;                  /* arguments behind the parts of a sum */
    struct DkPattern **arguments;   /* of a call, the parts of a sum, or the body of a function */
    uint32_t *bound;                /* of a place: the indices, in the order of the arguments */
    bool one;                       /* of a place in a sum: one part is enough */
    bool free;                      /* it can take what is left */
    bool optional;                  /* and nothing has to be left */
    bool twice;                     /* of a place: its variable stands somewhere else, too */
    bool bare;                      /* the variable has fewer arguments on the right side */
    bool typed;                     /* the types of its bound variables say something of the variable's type */
} DkPattern;

/* What a longer sum has besides the pattern stays beside the result. */
typedef enum { DK_NO_REST, DK_SUM_AROUND, DK_ONE_MORE } DkRest;

struct DkRule {
    DkRule *next;
    DkRule *alike;                  /* the next one that asks for the same head */
    DkTerm module, name;
    uint32_t arity, slots;
    DkRest rest;                    /* its value has the place behind the others */
    DkPattern *left;
    DkTerm *guards;                 /* for each slot what a guard asks for, or zero */
    DkTerm right;                   /* below one binder for each slot */
};

/* Checks that the rule keeps types. SLOTS says how many variables and guards
 * it has, the first ones may have a type in the file (or zero), and VALUES
 * has what the guards ask for (or zero). It becomes known with dk_add_rule. */
DkRule *dk_check_rule(DkKernel *k, DkPattern *left, uint32_t slots, const DkTerm *types,
                      const DkTerm *values, DkTerm right);
bool dk_add_rule(DkKernel *k, DkRule *rule);
void dk_free_rules(DkRule *rules);
/* The fewest arguments that each variable of the rule has in the term. */
bool dk_fewest(DkKernel *k, DkTerm t, uint32_t *least);
/* The same without the check. */
DkRule *dk_make_rule(DkKernel *k, const DkSymbol *symbol, const DkPattern *left, uint32_t slots,
                     const DkTerm *values, DkTerm right);
/* The term with the values of the rule's variables, which stand on the stack. */
DkTerm dk_fill(DkKernel *k, const DkRule *rule, DkTerm t, size_t values);
DkTerm dk_rule_variable(DkKernel *k, uint32_t slot);
/* The arguments of the call are the topmost ones of the stack, down to
 * BASE. If a rule fires, they are gone and the answer is what it makes. */
DkTerm dk_fire(DkKernel *k, const DkSymbol *symbol, size_t base);
/* Whether several rules can fit one term. */
bool dk_rules_overlap(DkKernel *k);
/* Which of so many results is taken in this way. */
uint32_t dk_choose(DkKernel *k, uint32_t of);
/* The ways of a question, one after the other. */
struct DkSearch { uint32_t at, base; };
struct DkSearch dk_search(DkKernel *k);
bool dk_next_way(DkKernel *k, const struct DkSearch *s);
void dk_end_search(DkKernel *k, const struct DkSearch *s);
/* Whether two terms are the same without any choice. Then what is the same as
 * one of them in some way is the same as the other. */
bool dk_same_anyway(DkKernel *k, DkTerm a, DkTerm b);
/* Whether two results count as one. */
bool dk_alike(DkKernel *k, DkTerm a, DkTerm b);
/* Two sums of the symbol with the same parts. */
bool dk_same_sum(DkKernel *k, const DkSymbol *symbol, DkTerm a, DkTerm b);
DkTerm dk_normal_sum(DkKernel *k, const DkSymbol *symbol, DkTerm a, DkTerm b);

typedef struct {
    const char *const *folders;
    uint32_t folder_count;
    bool explicit_import;
    bool quiet;                     /* no answers of #EVAL, #INFER and #CHECK are wanted */
    bool strict_arity;              /* the right side gives a variable as many arguments as the pattern */
    bool left_linear;               /* a pattern has each variable once */
    DkProfile profile;
} DkOptions;

/* Reads a file and the modules that it needs, and checks their entries. */
DkStatus dk_check_file(DkKernel *k, const DkOptions *options, const char *path, uint64_t *entries);

#endif

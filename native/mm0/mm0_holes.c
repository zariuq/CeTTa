/* mm0_holes.c - what the theorems of a theory rest on when proofs may be
 * incomplete (mm0.h "incomplete proofs").
 *
 * The record of a proof is the theorems it cites and the holes it leaves.
 * Nothing is copied from a theorem to those that cite it, so the record grows
 * with the proofs.  A proof cites only theorems before its own; one pass over
 * the theorems therefore answers a question: downwards for all that a theorem
 * rests on, upwards for the verdict of each.  Names, owners and fillings of the
 * holes are in the ledger that every kernel with holes uses. */
#include "mm0_internal.h"
#include "../rule_module/rc_hole_ledger.h"

#include <stdio.h>
#include <stdlib.h>

#define NO_HOLE UINT32_MAX

typedef struct {
    Mm0Hole hole;
    uint32_t filled_before;  /* the hole filled last before this one, or NO_HOLE */
    bool settled;            /* filled, and what filled it rests on no open hole */
} HoleRecord;

/* Where the entries of a theorem end.  They begin where those of the theorem
 * before it end. */
typedef struct {
    size_t cites;
    uint32_t holes;
    uint8_t verdict;
} ProofRecord;

struct Mm0Holes {
    RcHoleLedger *ledger;
    HoleRecord *holes;       /* by position in the ledger */
    size_t cap_holes;
    ProofRecord *proofs;     /* by theorem */
    size_t cap_proofs;
    uint32_t *cites;
    size_t cap_cites;
    size_t judged;           /* so many theorems have an up-to-date verdict */
    uint32_t last_filled;
};

static size_t cites_before(const Mm0Holes *h, size_t thm) { return thm ? h->proofs[thm - 1].cites : 0; }
static uint32_t holes_before(const Mm0Holes *h, size_t thm) { return thm ? h->proofs[thm - 1].holes : 0; }

Mm0Status mm0_theory_permit_holes(Mm0Theory *theory) {
    if (!theory || theory->norder) return MM0_MALFORMED;
    if (theory->holes) return MM0_OK;
    Mm0Holes *h = calloc(1, sizeof *h);
    if (!h) return MM0_NOMEM;
    h->last_filled = NO_HOLE;
    h->ledger = rc_hole_ledger_new(NULL);
    if (!h->ledger) { free(h); return MM0_NOMEM; }
    theory->holes = h;
    return MM0_OK;
}

void mm0_holes_free(Mm0Holes *h) {
    if (!h) return;
    rc_hole_ledger_free(h->ledger);
    free(h->holes);
    free(h->proofs);
    free(h->cites);
    free(h);
}

size_t mm0_holes_bytes(const Mm0Holes *h) {
    if (!h) return 0;
    return sizeof *h + h->cap_holes * sizeof *h->holes + h->cap_proofs * sizeof *h->proofs +
        h->cap_cites * sizeof *h->cites;
}

const RcHoleLedger *mm0_theory_holes(const Mm0Theory *theory) {
    return theory && theory->holes ? theory->holes->ledger : NULL;
}

const Mm0Hole *mm0_theory_hole(const Mm0Theory *theory, uint32_t hole) {
    return hole < rc_hole_ledger_len(mm0_theory_holes(theory)) ? &theory->holes->holes[hole].hole : NULL;
}

/* ---- recording ----------------------------------------------------------- */

/* The k-th hole of theorem T is "T.hole.k".  An unnamed theorem goes by its
 * index, and the colon keeps its holes apart from those of any named one. */
static bool enter_hole(RcHoleLedger *ledger, const char *owner, uint32_t thm, uint32_t k,
                       const Mm0Hole *hole) {
    char label[32];
    snprintf(label, sizeof label, "#thm%lu", (unsigned long)thm);
    const char *who = owner ? owner : label;
    size_t size = strlen(who) + 32;
    char *name = malloc(size);
    if (!name) return false;
    snprintf(name, size, "%s%chole.%lu", who, owner ? '.' : ':', (unsigned long)k);
    bool ok = rc_hole_ledger_add(ledger, 0, name, who, thm, k, hole->position, hole->kind, "", NULL, 0, NULL);
    free(name);
    return ok;
}

bool mm0_holes_record(Mm0Theory *theory, const Mm0ThmDecl *decl, const Mm0Proof *proof) {
    static const Mm0Proof none = {0};
    Mm0Holes *h = theory->holes;
    if (!proof) {
        /* An unknown proof must not pass for a complete one. */
        if (!(decl->flags & MM0_DECL_AXIOM)) return false;
        proof = &none;
    }
    size_t thm = theory->nthms, ncites = cites_before(h, thm);
    uint32_t nholes = holes_before(h, thm);
    if (proof->nholes >= NO_HOLE - nholes || proof->ncites > SIZE_MAX - ncites ||
        !MM0_RESERVE(h->proofs, h->cap_proofs, thm + 1) ||
        !MM0_RESERVE(h->cites, h->cap_cites, ncites + proof->ncites) ||
        !MM0_RESERVE(h->holes, h->cap_holes, nholes + proof->nholes))
        return false;
    for (uint32_t k = 0; k < proof->nholes; ++k) {
        if (!enter_hole(h->ledger, decl->name, (uint32_t)thm, k, &proof->holes[k])) {
            rc_hole_ledger_truncate(h->ledger, nholes);
            return false;
        }
        h->holes[nholes + k] = (HoleRecord){.hole = proof->holes[k], .filled_before = NO_HOLE};
    }
    if (proof->ncites) memcpy(h->cites + ncites, proof->cites, proof->ncites * sizeof *h->cites);
    h->proofs[thm] = (ProofRecord){.cites = ncites + proof->ncites, .holes = nholes + (uint32_t)proof->nholes};
    return true;
}

void mm0_holes_rollback(Mm0Theory *theory) {
    Mm0Holes *h = theory->holes;
    rc_hole_ledger_truncate(h->ledger, holes_before(h, theory->nthms));
    if (h->judged > theory->nthms) h->judged = theory->nthms;
}

/* ---- what a theorem rests on --------------------------------------------- */

/* The axioms and open holes below these theorems. */
static Mm0Status basis_below(const Mm0Theory *theory, const uint32_t *thms, size_t n, Mm0Basis *basis) {
    const Mm0Holes *h = theory->holes;
    size_t top = 0;
    for (size_t i = 0; i < n; ++i)
        if (thms[i] >= top) top = (size_t)thms[i] + 1;
    uint8_t *used = calloc(top ? top : 1, 1);
    uint32_t *axioms = NULL, *holes = NULL;
    size_t naxioms = 0, nholes = 0, cap_axioms = 0, cap_holes = 0;
    bool ok = used != NULL;
    for (size_t i = 0; ok && i < n; ++i) used[thms[i]] = 1;
    for (size_t t = top; ok && t-- > 0;) {
        if (!used[t]) continue;
        if (theory->thms[t].flags & MM0_DECL_AXIOM) {
            ok = MM0_RESERVE(axioms, cap_axioms, naxioms + 1);
            if (ok) axioms[naxioms++] = (uint32_t)t;
            continue;
        }
        for (size_t c = cites_before(h, t); c < h->proofs[t].cites; ++c) used[h->cites[c]] = 1;
        for (uint32_t k = holes_before(h, t); ok && k < h->proofs[t].holes; ++k) {
            ok = MM0_RESERVE(holes, cap_holes, nholes + 1);
            if (ok) holes[nholes++] = k;
        }
    }
    ok = ok && rc_hole_ledger_resolve(h->ledger, axioms, (uint32_t)naxioms, holes, (uint32_t)nholes,
                                      &basis->axioms, &basis->naxioms, &basis->holes, &basis->nholes);
    free(used);
    free(axioms);
    free(holes);
    return ok ? MM0_OK : MM0_NOMEM;
}

Mm0Status mm0_theorem_basis(const Mm0Theory *theory, uint32_t thm, Mm0Basis *basis) {
    *basis = (Mm0Basis){0};
    if (!theory || !theory->holes || thm >= theory->nthms) return MM0_MALFORMED;
    return basis_below(theory, &thm, 1, basis);
}

/* The ledger was made with the standard allocator. */
void mm0_basis_free(Mm0Basis *basis) {
    free(basis->axioms);
    free(basis->holes);
    *basis = (Mm0Basis){0};
}

/* ---- verdicts ------------------------------------------------------------ */

/* A proof fills a hole on the strength of holes that are open at that moment,
 * so those that were filled since come later: take the last filling first. */
static void settle(Mm0Holes *h) {
    for (uint32_t i = h->last_filled; i != NO_HOLE; i = h->holes[i].filled_before) {
        RcHoleView view;
        bool settled = rc_hole_ledger_get(h->ledger, i, &view);
        for (uint32_t k = 0; settled && k < view.fill_hole_count; ++k)
            settled = h->holes[view.fill_holes[k]].settled;
        h->holes[i].settled = settled;
    }
}

static Mm0ThmVerdict judge(const Mm0Theory *theory, size_t thm) {
    const Mm0Holes *h = theory->holes;
    if (theory->thms[thm].flags & MM0_DECL_AXIOM) return MM0_VERDICT_AXIOM;
    bool complete = true;
    for (uint32_t k = holes_before(h, thm); k < h->proofs[thm].holes; ++k) {
        RcHoleView view;
        if (!rc_hole_ledger_get(h->ledger, k, &view) || view.status == RC_HOLE_OPEN)
            return MM0_VERDICT_ADMITTED;
        complete = complete && h->holes[k].settled;
    }
    for (size_t c = cites_before(h, thm); complete && c < h->proofs[thm].cites; ++c) {
        uint8_t below = h->proofs[h->cites[c]].verdict;
        complete = below == MM0_VERDICT_AXIOM || below == MM0_VERDICT_VERIFIED;
    }
    return complete ? MM0_VERDICT_VERIFIED : MM0_VERDICT_DEPENDENT;
}

Mm0ThmVerdict mm0_theorem_verdict(Mm0Theory *theory, uint32_t thm) {
    if (!theory || thm >= theory->nthms) return MM0_VERDICT_ABSENT;
    Mm0Holes *h = theory->holes;
    if (!h) return theory->thms[thm].flags & MM0_DECL_AXIOM ? MM0_VERDICT_AXIOM : MM0_VERDICT_VERIFIED;
    if (!h->judged) settle(h);
    for (; h->judged <= thm; ++h->judged) h->proofs[h->judged].verdict = (uint8_t)judge(theory, h->judged);
    return (Mm0ThmVerdict)h->proofs[thm].verdict;
}

/* ---- filling ------------------------------------------------------------- */

Mm0Status mm0_holes_fill(Mm0Theory *theory, uint32_t hole, const uint32_t *cites, size_t ncites) {
    Mm0Holes *h = theory->holes;
    Mm0Basis basis = {0};
    Mm0Status status = basis_below(theory, cites, ncites, &basis);
    for (uint32_t i = 0; status == MM0_OK && i < basis.nholes; ++i)
        if (basis.holes[i] == hole) status = MM0_REFUSED;
    if (status == MM0_OK && !rc_hole_ledger_fill(h->ledger, hole, basis.axioms, basis.naxioms,
                                                 basis.holes, basis.nholes))
        status = MM0_NOMEM;
    mm0_basis_free(&basis);
    if (status != MM0_OK) return status;
    h->holes[hole].filled_before = h->last_filled;
    h->last_filled = hole;
    /* a verdict can only change for the better now, but anywhere */
    h->judged = 0;
    return MM0_OK;
}

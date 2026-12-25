#ifndef CETTA_TCALC_CONSTRUCT_H
#define CETTA_TCALC_CONSTRUCT_H

#include "tcalc_formation.h"
#include "tcalc_term_memo.h"

/* A constructor applied to parts whose sorts are known. A field that the sort
 * of a later part shows is left out. So F and X are the parts of
 *
 *     (telescope "Ap" (Pi "Sort" (A. (Pi "Sort" (B.
 *                     (Pi ("Fun" A B) (f. (Pi A (x. (result B))))))))))
 *
 * and the sort of F gives A and B. A constructor keeps what it is applied to,
 * so comparing the sorts, from the last part to the first, settles every such
 * field. A field that later sorts have only as an applied function is no such
 * field, and it is a part. If the sort of the whole term is given, then it is
 * compared before the parts, and what it shows is left out as well.
 *
 * This writes a term. It says that the sorts of the parts fit together, and
 * not that a part has the sort that it comes with. */

/* What does not fit. Another number of parts is needed if `parts` is not
 * NO_NUMBER. Otherwise the part with this number, from one, or for zero the
 * whole term, has the sort `sort`, zero if it came without one, and the
 * declaration wants `wanted`, where the symbol _ stands for what is not known. */
typedef struct {
    uint32_t parts, part;
    TcTerm sort, wanted;
} TcMisfit;
enum { TC_NO_NUMBER = UINT32_MAX };

/* A part is a term and its sort, computed and in form. EXPECTED is such a sort
 * or zero. One unit for each application in a sort that is computed here. */
TcDecision tc_construct(TcTerms *terms, const ProgramView *program, const TcConstructor *constructor,
                        const TcSortEntry *parts, uint32_t count, TcTerm expected,
                        TcSortEntry *made, TcMisfit *misfit, uint64_t *remaining);

/* The sort of an abstraction, from the sorts of its variable and of its body.
 * That of the body is below the binder. */
TcTerm tc_abstraction_sort(TcTerms *terms, TcTerm variable, TcTerm body);

/* A type in a declaration is a sort, or a telescope whose fields have sorts.
 * The result of a telescope can be a sort as well, or the name of a judgment. */
typedef enum { TC_TYPE_SORT, TC_TYPE_CONSTRUCTOR, TC_TYPE_JUDGMENT } TcTypeForm;

/* Notes what this declaration uses as sorts, each in form. So a program says
 * what its sorts are: a universe is the sort of something that is used as a
 * sort, whatever its name is, and what is formed at a universe is a sort. */
TcDecision tc_note_sorts(TcTerms *terms, const ProgramView *program, TcTermMemo *used, TcTerm type, TcTypeForm form,
                         uint64_t *remaining);

/* Whether each sort in the declaration of a constructor is one of this
 * program: one that it uses, one that is formed at a universe, or what a
 * built-in former makes of such sorts. A program has functions if it declares
 * Arrow. If the answer is not yes, then WRONG is the first other sort. */
TcDecision tc_sorts_formed(TcTerms *terms, const ProgramView *program, const TcTermMemo *used,
                           const TcConstructor *constructor, TcTerm *wrong, uint64_t *remaining);

#endif

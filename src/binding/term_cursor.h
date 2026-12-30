#ifndef CETTA_BINDING_TERM_CURSOR_H
#define CETTA_BINDING_TERM_CURSOR_H

#include "../match.h"

/* Loan a value's lexical coordinate to one stable structural read. No
 * substitution, allocation or evaluation occurs. If the frame is absent,
 * defer to the exact matcher or to materialization. */
CettaGsltTermViewStatusV1 bindings_value_term_cursor_v1(
    const Bindings *bindings, BindingValue value,
    CettaGsltTermCursorV1 *target_out);

/* Children inherit the scope of the resolved parent. A contextual scope
 * names a frame by its full identity. Each observation resolves that
 * identity in its own binding image, so branches can see different values.
 * A missing frame or unresolved alias defers. The source term and any
 * activation view still have borrowed lifetimes. Keep the image stable
 * during each read and resolve again after a write or rollback. */
CettaGsltTermViewStatusV1 bindings_resolve_scoped_term_cursor_v1(
    void *context, CettaGsltTermCursorV1 source,
    CettaGsltTermCursorV1 *target_out);

#endif

/* Keep OCaml theorem values entirely on the HOL side. The only shared
 * objects are an embedding engine and scoped handles to ordinary atoms. */
#include "cetta_embed.h"
#include <caml/alloc.h>
#include <caml/custom.h>
#include <caml/fail.h>
#include <caml/memory.h>
#include <caml/mlvalues.h>
#include <stdlib.h>
#include <string.h>

#define ENGINE(x) (*(cetta_engine_t **)Data_custom_val(x))
#define ATOM(x) (*(cetta_atom_t **)Data_custom_val(x))

static void finish_engine(value v) {
    if (ENGINE(v)) {
        cetta_embed_engine_close(ENGINE(v));
        cetta_embed_engine_release(ENGINE(v));
        ENGINE(v) = NULL;
    }
}

static void finish_atom(value v) {
    if (ATOM(v)) cetta_embed_atom_release(ATOM(v));
    ATOM(v) = NULL;
}

static struct custom_operations engines = {
    .identifier = "proof.search.session", .finalize = finish_engine
};
static struct custom_operations atoms = {
    .identifier = "proof.search.atom", .finalize = finish_atom
};

static value capsule(void) {
    value v = caml_alloc_custom(&atoms, sizeof(cetta_atom_t *), 1, 2000);
    ATOM(v) = NULL;
    return v;
}

static void checked(cetta_status_t rc) {
    if (rc != CETTA_OK) caml_failwith(cetta_embed_status_name(rc));
}

static const char *cstring(value v) {
    if (strlen(String_val(v)) != caml_string_length(v))
        caml_invalid_argument("embedded zero in symbol or path");
    return String_val(v);
}

CAMLprim value proof_open(value root, value path) {
    CAMLparam2(root, path);
    CAMLlocal1(e);
    e = caml_alloc_custom(&engines, sizeof(cetta_engine_t *), 1, 1);
    ENGINE(e) = NULL;
    const char *file = cstring(path);
    cetta_engine_config_t cfg = {.size = sizeof cfg, .abi_version = CETTA_EMBED_ABI_VERSION,
        .language = "petta", .profile = "extended", .resource_root = cstring(root)};
    checked(cetta_embed_engine_new(&cfg, &ENGINE(e)));
    cetta_result_t *r = NULL;
    cetta_status_t rc = cetta_embed_load(ENGINE(e), file, NULL, &r);
    if (r && rc == CETTA_OK) rc = cetta_embed_result_status(r);
    if (r) cetta_embed_result_release(r);
    checked(rc);
    CAMLreturn(e);
}

CAMLprim value proof_close(value e) {
    finish_engine(e);
    return Val_unit;
}

CAMLprim value proof_release(value v) {
    finish_atom(v);
    return Val_unit;
}

/* Raw atoms are private to the OCaml adapter. All calls are synchronous. */
CAMLprim value proof_build(value e, value op, value data) {
    CAMLparam3(e, op, data);
    CAMLlocal1(v);
    v = capsule();
    if (!ENGINE(e)) caml_invalid_argument("closed session");
    switch (Int_val(op)) {
    case 0: checked(cetta_embed_atom_integer(ENGINE(e), Long_val(data), &ATOM(v))); break;
    case 1: checked(cetta_embed_atom_symbol(ENGINE(e), cstring(data), &ATOM(v))); break;
    case 2: checked(cetta_embed_atom_variable(ENGINE(e), "slot", &ATOM(v))); break;
    case 4: checked(cetta_embed_atom_string(ENGINE(e), cstring(data), &ATOM(v))); break;
    case 3: {
        size_t n = Wosize_val(data);
        cetta_atom_t **xs = n ? calloc(n, sizeof *xs) : NULL;
        if (n && !xs) caml_raise_out_of_memory();
        for (size_t i = 0; i < n; ++i) xs[i] = ATOM(Field(data, i));
        cetta_status_t rc = cetta_embed_atom_expression(ENGINE(e), xs, n, &ATOM(v));
        free(xs);
        checked(rc);
        break;
    }
    default: caml_invalid_argument("unknown atom constructor");
    }
    CAMLreturn(v);
}

CAMLprim value proof_call(value e, value name, value request) {
    CAMLparam3(e, name, request);
    CAMLlocal1(answer);
    answer = capsule();
    cetta_atom_t *head = NULL;
    cetta_result_t *result = NULL;
    if (!ENGINE(e)) caml_invalid_argument("closed session");
    checked(cetta_embed_atom_symbol(ENGINE(e), cstring(name), &head));
    cetta_status_t rc = cetta_embed_call(ENGINE(e), head, &ATOM(request), 1, NULL, &result);
    cetta_embed_atom_release(head);
    if (result && rc == CETTA_OK) rc = cetta_embed_result_status(result);
    size_t count = result ? cetta_embed_result_count(result) : 0;
    if (rc == CETTA_OK && count == 1)
        rc = cetta_embed_result_get(result, 0, &ATOM(answer));
    if (result) cetta_embed_result_release(result);
    checked(rc);
    if (count != 1) caml_failwith("search did not give one verdict");
    CAMLreturn(answer);
}

CAMLprim value proof_view(value v) {
    CAMLparam1(v);
    CAMLlocal3(x, out, child);
    int tag;
    switch (cetta_embed_atom_kind(ATOM(v))) {
    case CETTA_ATOM_INTEGER: {
        int64_t n;
        checked(cetta_embed_atom_get_integer(ATOM(v), &n));
        if (n > Max_long || n < Min_long) caml_failwith("integer outside OCaml range");
        x = Val_long(n);
        tag = 0;
        break;
    }
    case CETTA_ATOM_STRING:
    case CETTA_ATOM_SYMBOL: {
        size_t n;
        checked(cetta_embed_atom_get_text(ATOM(v), NULL, 0, &n));
        x = caml_alloc_string(n);
        checked(cetta_embed_atom_get_text(ATOM(v), (char *)Bytes_val(x), n, &n));
        tag = cetta_embed_atom_kind(ATOM(v)) == CETTA_ATOM_STRING ? 3 : 1;
        break;
    }
    case CETTA_ATOM_EXPRESSION: {
        size_t n = cetta_embed_atom_arity(ATOM(v));
        if (n > Max_wosize) caml_failwith("oversized result");
        x = caml_alloc(n, 0);
        for (size_t i = 0; i < n; ++i) Store_field(x, i, Val_unit);
        for (size_t i = 0; i < n; ++i) {
            child = capsule();
            checked(cetta_embed_atom_child(ATOM(v), i, &ATOM(child)));
            Store_field(x, i, child);
        }
        tag = 2;
        break;
    }
    default: caml_failwith("unexpected open or foreign output");
    }
    out = caml_alloc_small(1, tag);
    Field(out, 0) = x;
    CAMLreturn(out);
}

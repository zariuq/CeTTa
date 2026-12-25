#include "native/native_modules.h"

#include <stdatomic.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>

#include "eval.h"
#include "lang.h"
#include "library.h"
#include "library_supervise.h"
#include "petta_semantics.h"
#include "library_pattern.h"
#include "library_hol.h"
#include "library_transform.h"
#include "library_binary.h"
#include "library_heap.h"
#include "library_work.h"
#include "library_dag.h"
#include "library_syntax.h"
#include "lib_parse_inference_native.h"
#include "lib_parse_native_grammar.h"
#include "native/langdef_module.h"
#include "native/tptp_module.h"
#include "native/hol_light/hol_cetta_module.h"
#include "native/tcalc/tcalc_cetta_module.h"
#include "native/hol_light_module/holm_cetta_module.h"
#include "native/megalodon_module/mgm_instance.h"
#include "native/mm0/mm0_cetta_module.h"
#include "native/lean/lean_cetta_module.h"
#include "native/seal_module.h"
#include "native/interaction_module.h"
#include "native/megalodon/mg_cetta_module.h"
#include "native/compiled_languages.h"

#define CETTA_NATIVE_IMPORT_LANGDEF (1u << 25)
#define CETTA_NATIVE_IMPORT_HOL_KERNEL (UINT64_C(1) << 32)
#define CETTA_NATIVE_IMPORT_MM0_KERNEL (UINT64_C(1) << 33)
#define CETTA_NATIVE_IMPORT_SUPERVISE (UINT64_C(1) << 60)
/* the kernel modules compiled by rulec: HOL Light (native/hol_light_module)
 * and Megalodon (native/megalodon_module) */
#define CETTA_NATIVE_IMPORT_HOLM (UINT64_C(1) << 61)
#define CETTA_NATIVE_IMPORT_MGM (UINT64_C(1) << 62)

#define CETTA_NATIVE_IMPORT_LIST(X) \
    X(CETTA_NATIVE_IMPORT_BINARY) X(CETTA_NATIVE_IMPORT_WORK) \
    X(CETTA_NATIVE_IMPORT_HEAP) X(CETTA_NATIVE_IMPORT_DAG) \
    X(CETTA_NATIVE_IMPORT_SYNTAX) X(CETTA_NATIVE_IMPORT_GPARSE) \
    X(CETTA_NATIVE_IMPORT_LANGDEF) X(CETTA_NATIVE_IMPORT_PAT) \
    X(CETTA_NATIVE_IMPORT_HOL) X(CETTA_NATIVE_IMPORT_MM0_KERNEL) X(CETTA_NATIVE_IMPORT_HOL_KERNEL) \
    X(CETTA_NATIVE_IMPORT_SET) X(CETTA_NATIVE_IMPORT_INTERACTION) \
    X(CETTA_NATIVE_IMPORT_SEAL) X(CETTA_NATIVE_IMPORT_TRANSFORM) \
    X(CETTA_NATIVE_IMPORT_MEGALODON) X(CETTA_NATIVE_IMPORT_SUPERVISE) \
    X(CETTA_NATIVE_IMPORT_HOLM) X(CETTA_NATIVE_IMPORT_MGM)
#define CETTA_NATIVE_IMPORT_OR(bit) | (bit)
#define CETTA_NATIVE_IMPORT_SUM(bit) + (bit)
/* Distinct single bits: their sum equals their union exactly when no two are
 * equal (a repeated bit adds to the sum and not to the union). */
_Static_assert((0ull CETTA_NATIVE_IMPORT_LIST(CETTA_NATIVE_IMPORT_OR)) ==
               (0ull CETTA_NATIVE_IMPORT_LIST(CETTA_NATIVE_IMPORT_SUM)),
               "each native module has its own import bit");

static Atom *native_module_error(Arena *a, Atom *source, const char *message) {
    return atom_error(a, source, atom_string(a, message));
}

static bool native_text_arg(Atom *atom, const char **out) {
    if (!atom || !out)
        return false;
    if (atom->kind == ATOM_GROUNDED && atom->ground.gkind == GV_STRING) {
        *out = atom->ground.sval;
        return true;
    }
    if (atom->kind == ATOM_SYMBOL) {
        *out = atom_name_cstr(atom);
        return true;
    }
    return false;
}

static bool native_symbol_arg(Arena *a, Atom *atom, SymbolId *out) {
    if (!a || !atom || !out)
        return false;
    if (atom->kind == ATOM_SYMBOL) {
        /* Grammar entry points encode the start sort as a numeric key. */
        *out = atom_symbol_register_id(atom);
        return true;
    }
    if (atom->kind == ATOM_GROUNDED && atom->ground.gkind == GV_STRING) {
        *out = atom_symbol_current_id(atom_symbol(a, atom->ground.sval));
        return true;
    }
    return false;
}

typedef struct {
    char *data;
    size_t len;
    size_t cap;
} NativeTextBuilder;

static bool native_text_reserve(NativeTextBuilder *b, size_t extra) {
    size_t want;
    size_t next_cap;
    char *next;

    if (!b)
        return false;
    if (extra > SIZE_MAX - b->len - 1)
        return false;
    want = b->len + extra + 1;
    if (want <= b->cap)
        return true;
    next_cap = b->cap ? b->cap : 64;
    while (next_cap < want) {
        if (next_cap > SIZE_MAX / 2)
            return false;
        next_cap *= 2;
    }
    next = cetta_realloc(b->data, next_cap);
    b->data = next;
    b->cap = next_cap;
    return true;
}

static bool native_text_append_len(NativeTextBuilder *b,
                                   const char *text,
                                   size_t len) {
    if (!text)
        return false;
    if (!native_text_reserve(b, len))
        return false;
    memcpy(b->data + b->len, text, len);
    b->len += len;
    b->data[b->len] = '\0';
    return true;
}

static bool native_text_append(NativeTextBuilder *b, const char *text) {
    return native_text_append_len(b, text, strlen(text));
}

static bool native_int_arg(Atom *atom, int64_t *out) {
    if (!atom || !out)
        return false;
    if (atom->kind == ATOM_GROUNDED && atom->ground.gkind == GV_INT) {
        *out = atom->ground.ival;
        return true;
    }
    return false;
}

static const char *rho_native_fresh_name(uint32_t depth,
                                         char *buf,
                                         size_t buf_size) {
    static const char *base[] = {"x", "y", "z"};
    uint32_t suffix;
    const char *stem;

    if (depth < 3)
        return base[depth];
    suffix = ((depth - 3u) / 3u) + 1u;
    stem = base[(depth - 3u) % 3u];
    snprintf(buf, buf_size, "%s_rho%u", stem, suffix);
    return buf;
}

static bool rho_native_render_proc(Atom *node,
                                   const char **env,
                                   uint32_t env_len,
                                   NativeTextBuilder *out,
                                   char *error_buf,
                                   size_t error_buf_size);

static bool rho_native_set_error(char *error_buf,
                                 size_t error_buf_size,
                                 const char *message) {
    if (error_buf && error_buf_size > 0)
        snprintf(error_buf, error_buf_size, "%s", message);
    return false;
}

static bool rho_native_render_name(Atom *node,
                                   const char **env,
                                   uint32_t env_len,
                                   NativeTextBuilder *out,
                                   char *error_buf,
                                   size_t error_buf_size) {
    Atom *head;

    if (!node || node->kind != ATOM_EXPR || node->expr.len == 0)
        return rho_native_set_error(error_buf, error_buf_size,
                                    "bad rho name node");
    head = node->expr.elems[0];
    if (atom_is_symbol(head, "rho:quote") && node->expr.len == 2) {
        return native_text_append(out, "(rho:quote ") &&
               rho_native_render_proc(node->expr.elems[1], env, env_len, out,
                                      error_buf, error_buf_size) &&
               native_text_append(out, ")");
    }
    if (atom_is_symbol(head, "rho:bound") && node->expr.len == 2) {
        int64_t idx;
        if (!native_int_arg(node->expr.elems[1], &idx) ||
            idx < 0 || (uint64_t)idx >= env_len) {
            return rho_native_set_error(error_buf, error_buf_size,
                                        "rho:bound index out of scope");
        }
        return native_text_append(out, "$") &&
               native_text_append(out, env[(uint32_t)idx]);
    }
    if (atom_is_symbol(head, "rho:free") && node->expr.len == 2) {
        Atom *name = node->expr.elems[1];
        if (!name || (name->kind != ATOM_SYMBOL && name->kind != ATOM_VAR))
            return rho_native_set_error(error_buf, error_buf_size,
                                        "rho:free expects a name atom");
        return native_text_append(out, "$") &&
               native_text_append(out, atom_name_cstr(name));
    }
    return rho_native_set_error(error_buf, error_buf_size,
                                "unknown rho name node");
}

static bool rho_native_render_proc(Atom *node,
                                   const char **env,
                                   uint32_t env_len,
                                   NativeTextBuilder *out,
                                   char *error_buf,
                                   size_t error_buf_size) {
    Atom *head;

    if (atom_is_symbol(node, "rho:nil"))
        return native_text_append(out, "rho:nil");
    if (!node || node->kind != ATOM_EXPR || node->expr.len == 0)
        return rho_native_set_error(error_buf, error_buf_size,
                                    "bad rho proc node");
    head = node->expr.elems[0];
    if (atom_is_symbol(head, "rho:send") && node->expr.len == 3) {
        return native_text_append(out, "(rho:send ") &&
               rho_native_render_name(node->expr.elems[1], env, env_len, out,
                                      error_buf, error_buf_size) &&
               native_text_append(out, " ") &&
               rho_native_render_proc(node->expr.elems[2], env, env_len, out,
                                      error_buf, error_buf_size) &&
               native_text_append(out, ")");
    }
    if (atom_is_symbol(head, "rho:drop") && node->expr.len == 2) {
        return native_text_append(out, "(rho:drop ") &&
               rho_native_render_name(node->expr.elems[1], env, env_len, out,
                                      error_buf, error_buf_size) &&
               native_text_append(out, ")");
    }
    if (atom_is_symbol(head, "rho:par") && node->expr.len == 3) {
        return native_text_append(out, "(rho:par ") &&
               rho_native_render_proc(node->expr.elems[1], env, env_len, out,
                                      error_buf, error_buf_size) &&
               native_text_append(out, " ") &&
               rho_native_render_proc(node->expr.elems[2], env, env_len, out,
                                      error_buf, error_buf_size) &&
               native_text_append(out, ")");
    }
    if (atom_is_symbol(head, "rho:recv-db") && node->expr.len == 3) {
        char name_buf[32];
        const char *binder_name =
            rho_native_fresh_name(env_len, name_buf, sizeof(name_buf));
        const char **body_env =
            cetta_malloc(sizeof(char *) * ((size_t)env_len + 1u));
        bool ok;
        body_env[0] = binder_name;
        for (uint32_t i = 0; i < env_len; i++)
            body_env[i + 1] = env[i];
        ok = native_text_append(out, "(rho:recv ") &&
             rho_native_render_name(node->expr.elems[1], env, env_len, out,
                                    error_buf, error_buf_size) &&
             native_text_append(out, " $") &&
             native_text_append(out, binder_name) &&
             native_text_append(out, " ") &&
             rho_native_render_proc(node->expr.elems[2], body_env, env_len + 1u,
                                    out, error_buf, error_buf_size) &&
             native_text_append(out, ")");
        free(body_env);
        return ok;
    }
    return rho_native_set_error(error_buf, error_buf_size,
                                "unknown rho proc node");
}

static Atom *native_ok_string(Arena *a, const char *value) {
    return atom_expr2(a, atom_symbol(a, "Ok"), atom_string(a, value));
}

static Atom *native_err_string(Arena *a, const char *message) {
    return atom_expr2(a, atom_symbol(a, "Err"), atom_string(a, message));
}

static Atom *rho_native_canon_mrho_text(Arena *a, Atom *ast) {
    NativeTextBuilder out = {0};
    char error_buf[128];
    bool ok;

    error_buf[0] = '\0';
    ok = rho_native_render_proc(ast, NULL, 0, &out, error_buf, sizeof(error_buf));
    if (!ok) {
        free(out.data);
        return native_err_string(a, error_buf[0] ? error_buf : "rho-render-failed");
    }
    {
        Atom *result = native_ok_string(a, out.data ? out.data : "");
        free(out.data);
        return result;
    }
}

static Atom *gparse_make_cons_list(Arena *a, Atom **items, uint32_t len) {
    Atom *out = atom_symbol(a, "Nil");
    uint32_t i;

    for (i = len; i > 0; i--)
        out = atom_expr3(a, atom_symbol(a, "Cons"), items[i - 1], out);
    return out;
}

static Atom *gparse_rhs_item_atom(Arena *a, const CettaLpNativeSymbol *sym) {
    if (sym->kind == CETTA_LP_NATIVE_SYMBOL_TM) {
        Atom **elems = arena_alloc(a, sizeof(Atom *) * 2);
        elems[0] = atom_symbol(a, "Tm");
        elems[1] = atom_symbol_id(a, sym->name);
        return atom_expr(a, elems, 2);
    }
    if (sym->kind == CETTA_LP_NATIVE_SYMBOL_HL) {
        Atom **elems = arena_alloc(a, sizeof(Atom *) * 2);
        elems[0] = atom_symbol(a, "Hl");
        elems[1] = atom_symbol_id(a, sym->name);
        return atom_expr(a, elems, 2);
    }
    {
        Atom **elems = arena_alloc(a, sizeof(Atom *) * 3);
        elems[0] = atom_symbol(a, "HlB");
        elems[1] = atom_symbol_id(a, sym->name);
        elems[2] = atom_symbol_id(a, sym->scope);
        return atom_expr(a, elems, 3);
    }
}

static Atom *gparse_prod_atom(Arena *a, const CettaLpNativeProduction *prod) {
    Atom **rhs_items = NULL;
    Atom **elems = arena_alloc(a, sizeof(Atom *) * 4);
    uint32_t i;

    if (prod->rhs_len > 0) {
        rhs_items = arena_alloc(a, sizeof(Atom *) * prod->rhs_len);
        for (i = 0; i < prod->rhs_len; i++)
            rhs_items[i] = gparse_rhs_item_atom(a, &prod->rhs[i]);
    }
    elems[0] = atom_symbol(a, "Prod");
    elems[1] = atom_symbol_id(a, prod->label);
    elems[2] = atom_symbol_id(a, prod->lhs);
    elems[3] = gparse_make_cons_list(a, rhs_items, prod->rhs_len);
    return atom_expr(a, elems, 4);
}

static Atom *gparse_var_atom(Arena *a, const CettaLpNativeVarDecl *decl) {
    Atom **elems = arena_alloc(a, sizeof(Atom *) * 3);
    elems[0] = atom_symbol(a, "VarD");
    elems[1] = atom_symbol_id(a, decl->atom);
    elems[2] = atom_symbol_id(a, decl->nt);
    return atom_expr(a, elems, 3);
}

static Atom *gparse_lex_atom(Arena *a, const CettaLpNativeLexDecl *decl) {
    Atom **elems = arena_alloc(a, sizeof(Atom *) * 3);
    elems[0] = atom_symbol(a, "LexD");
    elems[1] = atom_symbol_id(a, decl->klass);
    elems[2] = atom_symbol_id(a, decl->nt);
    return atom_expr(a, elems, 3);
}

static Atom *gparse_grammar_data_atom(Arena *a,
                                      const CettaLpNativeGrammar *grammar) {
    Atom **lexes = NULL;
    Atom **vars = NULL;
    Atom **prods = NULL;
    Atom **elems = arena_alloc(a, sizeof(Atom *) * 4);
    uint32_t i;

    if (grammar->lex_len > 0) {
        lexes = arena_alloc(a, sizeof(Atom *) * grammar->lex_len);
        for (i = 0; i < grammar->lex_len; i++)
            lexes[i] = gparse_lex_atom(a, &grammar->lexes[i]);
    }
    if (grammar->var_len > 0) {
        vars = arena_alloc(a, sizeof(Atom *) * grammar->var_len);
        for (i = 0; i < grammar->var_len; i++)
            vars[i] = gparse_var_atom(a, &grammar->vars[i]);
    }
    if (grammar->production_len > 0) {
        prods = arena_alloc(a, sizeof(Atom *) * grammar->production_len);
        for (i = 0; i < grammar->production_len; i++)
            prods[i] = gparse_prod_atom(a, &grammar->productions[i]);
    }

    elems[0] = atom_symbol(a, "GParseGrammarData");
    elems[1] = gparse_make_cons_list(a, lexes, grammar->lex_len);
    elems[2] = gparse_make_cons_list(a, vars, grammar->var_len);
    elems[3] = gparse_make_cons_list(a, prods, grammar->production_len);
    return atom_expr(a, elems, 4);
}

static Atom *gparse_dispatch(struct CettaLibraryContext *ctx,
                             Space *space,
                             Arena *a,
                             Atom *head,
                             Atom **args,
                             uint32_t nargs) {
    const char *filename = NULL;
    const char *def_name = NULL;
    const char *token_filename = NULL;
    SymbolId start_nt = 0;
    CettaLpNativeGrammar grammar;
    CettaLpNativeGrammarSummary summary;
    CettaLpNativeSlrSummary slr_summary;
    char error_buf[256];
    Atom **elems;

    (void)ctx;
    (void)space;

    if (atom_is_symbol(head, "__cetta_lib_gparse_rho_canon_mrho_text")) {
        if (nargs != 1) {
            return native_module_error(
                a, head,
                "__cetta_lib_gparse_rho_canon_mrho_text expects a rho canonical AST");
        }
        return rho_native_canon_mrho_text(a, args[0]);
    }

    if (atom_is_symbol(head,
                       "__cetta_lib_gparse_inference_presentation") ||
        atom_is_symbol(head,
                       "__cetta_lib_gparse_inference_dag_presentation")) {
        Atom *result;
        bool compact = atom_is_symbol(
            head, "__cetta_lib_gparse_inference_dag_presentation");

        if (nargs != 3) {
            return native_module_error(
                a, head,
                "__cetta_lib_gparse_inference_presentation expects grammar, source, and tokens");
        }
        cetta_lp_native_grammar_init(&grammar);
        error_buf[0] = '\0';
        if (!cetta_lp_native_grammar_load_list(&grammar, args[0],
                                               error_buf,
                                               sizeof(error_buf))) {
            cetta_lp_native_grammar_free(&grammar);
            return native_module_error(
                a, head,
                error_buf[0] ? error_buf : "gparse grammar list load failed");
        }
        result = compact
            ? cetta_lp_native_inference_dag_presentation(
                &grammar, args[1], args[2], a,
                error_buf, sizeof(error_buf))
            : cetta_lp_native_inference_presentation(
                &grammar, args[1], args[2], a,
                error_buf, sizeof(error_buf));
        cetta_lp_native_grammar_free(&grammar);
        if (!result) {
            return native_module_error(
                a, head,
                error_buf[0] ? error_buf
                             : "gparse inference presentation failed");
        }
        return atom_expr2(a, atom_symbol(a, "return"), result);
    }

    if (atom_is_symbol(head,
                       "__cetta_lib_gparse_inference_dag") ||
        atom_is_symbol(head,
                       "__cetta_lib_gparse_inference_dag_proof")) {
        Atom *result;
        bool compact = atom_is_symbol(
            head, "__cetta_lib_gparse_inference_dag_proof");

        if (nargs != 5 || !native_symbol_arg(a, args[2], &start_nt)) {
            return native_module_error(
                a, head,
                "__cetta_lib_gparse_inference_dag expects grammar, source, start sort, tokens, and certificate");
        }
        cetta_lp_native_grammar_init(&grammar);
        error_buf[0] = '\0';
        if (!cetta_lp_native_grammar_load_list(&grammar, args[0],
                                               error_buf,
                                               sizeof(error_buf))) {
            cetta_lp_native_grammar_free(&grammar);
            return native_module_error(
                a, head,
                error_buf[0] ? error_buf : "gparse grammar list load failed");
        }
        result = compact
            ? cetta_lp_native_inference_dag_proof(
                &grammar, args[1], start_nt, args[3], args[4], a,
                error_buf, sizeof(error_buf))
            : cetta_lp_native_inference_dag(
                &grammar, args[1], start_nt, args[3], args[4], a,
                error_buf, sizeof(error_buf));
        cetta_lp_native_grammar_free(&grammar);
        if (!result) {
            return native_module_error(
                a, head,
                error_buf[0] ? error_buf
                             : "gparse inference DAG construction failed");
        }
        return atom_expr2(a, atom_symbol(a, "return"), result);
    }

    if (atom_is_symbol(head, "__cetta_lib_gparse_grammar_summary")) {
        if (nargs != 2 ||
            !native_text_arg(args[0], &filename) ||
            !native_text_arg(args[1], &def_name)) {
            return native_module_error(a, head,
                                       "__cetta_lib_gparse_grammar_summary expects filename and definition");
        }
        cetta_lp_native_grammar_init(&grammar);
        error_buf[0] = '\0';
        if (!cetta_lp_native_grammar_load_file(&grammar, filename, def_name,
                                               error_buf, sizeof(error_buf))) {
            cetta_lp_native_grammar_free(&grammar);
            return native_module_error(
                a, head, error_buf[0] ? error_buf : "gparse grammar load failed");
        }
        cetta_lp_native_grammar_summary(&grammar, &summary);
        cetta_lp_native_grammar_free(&grammar);

        elems = arena_alloc(a, sizeof(Atom *) * 5);
        elems[0] = atom_symbol(a, "GParseGrammarSummary");
        elems[1] = atom_int(a, summary.lex_len);
        elems[2] = atom_int(a, summary.var_len);
        elems[3] = atom_int(a, summary.production_len);
        elems[4] = atom_int(a, summary.binder_hole_count);
        return atom_expr(a, elems, 5);
    }
    if (atom_is_symbol(head, "__cetta_lib_gparse_grammar_data")) {
        if (nargs != 2 ||
            !native_text_arg(args[0], &filename) ||
            !native_text_arg(args[1], &def_name)) {
            return native_module_error(
                a, head,
                "__cetta_lib_gparse_grammar_data expects filename and definition");
        }
        cetta_lp_native_grammar_init(&grammar);
        error_buf[0] = '\0';
        if (!cetta_lp_native_grammar_load_file(&grammar, filename, def_name,
                                               error_buf, sizeof(error_buf))) {
            cetta_lp_native_grammar_free(&grammar);
            return native_module_error(
                a, head, error_buf[0] ? error_buf : "gparse grammar load failed");
        }
        {
            Atom *result = gparse_grammar_data_atom(a, &grammar);
            cetta_lp_native_grammar_free(&grammar);
            return result;
        }
    }
    if (!atom_is_symbol(head, "__cetta_lib_gparse_slr_summary"))
        goto maybe_parse_shared;
    if (nargs != 3 ||
        !native_text_arg(args[0], &filename) ||
        !native_text_arg(args[1], &def_name) ||
        !native_symbol_arg(a, args[2], &start_nt)) {
        return native_module_error(
            a, head,
            "__cetta_lib_gparse_slr_summary expects filename, definition, and start");
    }
    cetta_lp_native_grammar_init(&grammar);
    error_buf[0] = '\0';
    if (!cetta_lp_native_grammar_load_file(&grammar, filename, def_name,
                                           error_buf, sizeof(error_buf))) {
        cetta_lp_native_grammar_free(&grammar);
        return native_module_error(
            a, head, error_buf[0] ? error_buf : "gparse grammar load failed");
    }
    if (!cetta_lp_native_slr_summary(&grammar, start_nt,
                                     &slr_summary, error_buf, sizeof(error_buf))) {
        cetta_lp_native_grammar_free(&grammar);
        return native_module_error(
            a, head, error_buf[0] ? error_buf : "gparse SLR summary failed");
    }
    cetta_lp_native_grammar_free(&grammar);

    elems = arena_alloc(a, sizeof(Atom *) * 7);
    elems[0] = atom_symbol(a, "GParseSLRSummary");
    elems[1] = atom_int(a, slr_summary.state_len);
    elems[2] = atom_int(a, slr_summary.shift_len);
    elems[3] = atom_int(a, slr_summary.goto_len);
    elems[4] = atom_int(a, slr_summary.reduce_len);
    elems[5] = atom_int(a, slr_summary.accept_len);
    elems[6] = atom_int(a, slr_summary.conflict_len);
    return atom_expr(a, elems, 7);

maybe_parse_shared:
    if (!atom_is_symbol(head, "__cetta_lib_gparse_slr_parse_shared"))
        goto maybe_glr_class;
    if (nargs != 4 ||
        !native_text_arg(args[0], &filename) ||
        !native_text_arg(args[1], &def_name) ||
        !native_symbol_arg(a, args[2], &start_nt)) {
        return native_module_error(
            a, head,
            "__cetta_lib_gparse_slr_parse_shared expects filename, definition, start, and tokens");
    }
    cetta_lp_native_grammar_init(&grammar);
    error_buf[0] = '\0';
    if (!cetta_lp_native_grammar_load_file(&grammar, filename, def_name,
                                           error_buf, sizeof(error_buf))) {
        cetta_lp_native_grammar_free(&grammar);
        return native_module_error(
            a, head, error_buf[0] ? error_buf : "gparse grammar load failed");
    }
    {
        Atom *parsed =
            cetta_lp_native_slr_parse_shared(&grammar, start_nt, args[3], a,
                                             error_buf, sizeof(error_buf));
        cetta_lp_native_grammar_free(&grammar);
        if (!parsed) {
            return native_module_error(
                a, head, error_buf[0] ? error_buf : "gparse SLR parse failed");
        }
        return parsed;
    }

maybe_glr_class:
    if (!atom_is_symbol(head, "__cetta_lib_gparse_glr_class"))
        goto maybe_glr_shared;
    if (nargs != 4 ||
        !native_text_arg(args[0], &filename) ||
        !native_text_arg(args[1], &def_name) ||
        !native_symbol_arg(a, args[2], &start_nt)) {
        return native_module_error(
            a, head,
            "__cetta_lib_gparse_glr_class expects filename, definition, start, and tokens");
    }
    cetta_lp_native_grammar_init(&grammar);
    error_buf[0] = '\0';
    if (!cetta_lp_native_grammar_load_file(&grammar, filename, def_name,
                                           error_buf, sizeof(error_buf))) {
        cetta_lp_native_grammar_free(&grammar);
        return native_module_error(
            a, head, error_buf[0] ? error_buf : "gparse grammar load failed");
    }
    {
        Atom *parsed =
            cetta_lp_native_glr_parse_class(&grammar, start_nt, args[3], a,
                                            error_buf, sizeof(error_buf));
        cetta_lp_native_grammar_free(&grammar);
        if (!parsed) {
            return native_module_error(
                a, head, error_buf[0] ? error_buf : "gparse GLR class failed");
        }
        return parsed;
    }

maybe_glr_shared:
    if (atom_is_symbol(head, "__cetta_lib_gparse_glr_parse_list_shared")) {
        Atom *parsed;

        if (nargs != 3 || !native_symbol_arg(a, args[1], &start_nt)) {
            return native_module_error(
                a, head,
                "__cetta_lib_gparse_glr_parse_list_shared expects grammar, start, and tokens");
        }
        cetta_lp_native_grammar_init(&grammar);
        error_buf[0] = '\0';
        if (!cetta_lp_native_grammar_load_list(&grammar, args[0],
                                               error_buf,
                                               sizeof(error_buf))) {
            cetta_lp_native_grammar_free(&grammar);
            return native_module_error(
                a, head,
                error_buf[0] ? error_buf
                             : "gparse runtime grammar load failed");
        }
        parsed = cetta_lp_native_glr_parse_shared(
            &grammar, start_nt, args[2], a, error_buf, sizeof(error_buf));
        cetta_lp_native_grammar_free(&grammar);
        if (!parsed) {
            return native_module_error(
                a, head,
                error_buf[0] ? error_buf
                             : "gparse GLR runtime-grammar parse failed");
        }
        return parsed;
    }
    if (!atom_is_symbol(head, "__cetta_lib_gparse_glr_parse_shared"))
        goto maybe_glr_forest_summary;
    if (nargs != 4 ||
        !native_text_arg(args[0], &filename) ||
        !native_text_arg(args[1], &def_name) ||
        !native_symbol_arg(a, args[2], &start_nt)) {
        return native_module_error(
            a, head,
            "__cetta_lib_gparse_glr_parse_shared expects filename, definition, start, and tokens");
    }
    cetta_lp_native_grammar_init(&grammar);
    error_buf[0] = '\0';
    if (!cetta_lp_native_grammar_load_file(&grammar, filename, def_name,
                                           error_buf, sizeof(error_buf))) {
        cetta_lp_native_grammar_free(&grammar);
        return native_module_error(
            a, head, error_buf[0] ? error_buf : "gparse grammar load failed");
    }
    {
        Atom *parsed =
            cetta_lp_native_glr_parse_shared(&grammar, start_nt, args[3], a,
                                             error_buf, sizeof(error_buf));
        cetta_lp_native_grammar_free(&grammar);
        if (!parsed) {
            return native_module_error(
                a, head, error_buf[0] ? error_buf : "gparse GLR shared parse failed");
        }
        return parsed;
    }

maybe_glr_forest_summary:
    if (!atom_is_symbol(head, "__cetta_lib_gparse_glr_forest_summary"))
        goto maybe_glr_forest_signature;
    if (nargs != 4 ||
        !native_text_arg(args[0], &filename) ||
        !native_text_arg(args[1], &def_name) ||
        !native_symbol_arg(a, args[2], &start_nt)) {
        return native_module_error(
            a, head,
            "__cetta_lib_gparse_glr_forest_summary expects filename, definition, start, and tokens");
    }
    cetta_lp_native_grammar_init(&grammar);
    error_buf[0] = '\0';
    if (!cetta_lp_native_grammar_load_file(&grammar, filename, def_name,
                                           error_buf, sizeof(error_buf))) {
        cetta_lp_native_grammar_free(&grammar);
        return native_module_error(
            a, head, error_buf[0] ? error_buf : "gparse grammar load failed");
    }
    {
        Atom *summary =
            cetta_lp_native_glr_forest_summary(&grammar, start_nt, args[3], a,
                                               error_buf, sizeof(error_buf));
        cetta_lp_native_grammar_free(&grammar);
        if (!summary) {
            return native_module_error(
                a, head, error_buf[0] ? error_buf : "gparse GLR forest summary failed");
        }
        return summary;
    }

maybe_glr_forest_signature:
    if (!atom_is_symbol(head, "__cetta_lib_gparse_glr_forest_signature"))
        goto maybe_glr_forest_signature_digest;
    if (nargs != 4 ||
        !native_text_arg(args[0], &filename) ||
        !native_text_arg(args[1], &def_name) ||
        !native_symbol_arg(a, args[2], &start_nt)) {
        return native_module_error(
            a, head,
            "__cetta_lib_gparse_glr_forest_signature expects filename, definition, start, and tokens");
    }
    cetta_lp_native_grammar_init(&grammar);
    error_buf[0] = '\0';
    if (!cetta_lp_native_grammar_load_file(&grammar, filename, def_name,
                                           error_buf, sizeof(error_buf))) {
        cetta_lp_native_grammar_free(&grammar);
        return native_module_error(
            a, head, error_buf[0] ? error_buf : "gparse grammar load failed");
    }
    {
        Atom *signature =
            cetta_lp_native_glr_forest_signature(&grammar, start_nt, args[3], a,
                                                 error_buf, sizeof(error_buf));
        cetta_lp_native_grammar_free(&grammar);
        if (!signature) {
            return native_module_error(
                a, head, error_buf[0] ? error_buf : "gparse GLR forest signature failed");
        }
        return signature;
    }

maybe_glr_forest_signature_digest:
    if (!atom_is_symbol(head, "__cetta_lib_gparse_glr_forest_signature_digest"))
        goto maybe_glr_forest_data;
    if (nargs != 4 ||
        !native_text_arg(args[0], &filename) ||
        !native_text_arg(args[1], &def_name) ||
        !native_symbol_arg(a, args[2], &start_nt)) {
        return native_module_error(
            a, head,
            "__cetta_lib_gparse_glr_forest_signature_digest expects filename, definition, start, and tokens");
    }
    cetta_lp_native_grammar_init(&grammar);
    error_buf[0] = '\0';
    if (!cetta_lp_native_grammar_load_file(&grammar, filename, def_name,
                                           error_buf, sizeof(error_buf))) {
        cetta_lp_native_grammar_free(&grammar);
        return native_module_error(
            a, head, error_buf[0] ? error_buf : "gparse grammar load failed");
    }
    {
        Atom *digest =
            cetta_lp_native_glr_forest_signature_digest(
                &grammar, start_nt, args[3], a, error_buf, sizeof(error_buf));
        cetta_lp_native_grammar_free(&grammar);
        if (!digest) {
            return native_module_error(
                a, head, error_buf[0] ? error_buf : "gparse GLR forest signature digest failed");
        }
        return digest;
    }

maybe_glr_forest_data:
    if (!atom_is_symbol(head, "__cetta_lib_gparse_glr_forest_data"))
        goto maybe_gll_shared;
    if (nargs != 4 ||
        !native_text_arg(args[0], &filename) ||
        !native_text_arg(args[1], &def_name) ||
        !native_symbol_arg(a, args[2], &start_nt)) {
        return native_module_error(
            a, head,
            "__cetta_lib_gparse_glr_forest_data expects filename, definition, start, and tokens");
    }
    cetta_lp_native_grammar_init(&grammar);
    error_buf[0] = '\0';
    if (!cetta_lp_native_grammar_load_file(&grammar, filename, def_name,
                                           error_buf, sizeof(error_buf))) {
        cetta_lp_native_grammar_free(&grammar);
        return native_module_error(
            a, head, error_buf[0] ? error_buf : "gparse grammar load failed");
    }
    {
        Atom *forest =
            cetta_lp_native_glr_forest_data(&grammar, start_nt, args[3], a,
                                            error_buf, sizeof(error_buf));
        cetta_lp_native_grammar_free(&grammar);
        if (!forest) {
            return native_module_error(
                a, head, error_buf[0] ? error_buf : "gparse GLR forest data failed");
        }
        return forest;
    }

maybe_gll_shared:
    if (atom_is_symbol(head, "__cetta_lib_gparse_gll_parse_list_shared")) {
        Atom *parsed;

        if (nargs != 3 || !native_symbol_arg(a, args[1], &start_nt)) {
            return native_module_error(
                a, head,
                "__cetta_lib_gparse_gll_parse_list_shared expects grammar, start, and tokens");
        }
        cetta_lp_native_grammar_init(&grammar);
        error_buf[0] = '\0';
        if (!cetta_lp_native_grammar_load_list(&grammar, args[0],
                                               error_buf,
                                               sizeof(error_buf))) {
            cetta_lp_native_grammar_free(&grammar);
            return native_module_error(
                a, head,
                error_buf[0] ? error_buf
                             : "gparse runtime grammar load failed");
        }
        parsed = cetta_lp_native_gll_parse_shared(
            &grammar, start_nt, args[2], a, error_buf, sizeof(error_buf));
        cetta_lp_native_grammar_free(&grammar);
        if (!parsed) {
            return native_module_error(
                a, head,
                error_buf[0] ? error_buf
                             : "gparse GLL runtime-grammar parse failed");
        }
        return parsed;
    }
    if (!atom_is_symbol(head, "__cetta_lib_gparse_gll_parse_shared"))
        goto maybe_gll_recognize;
    if (nargs != 4 ||
        !native_text_arg(args[0], &filename) ||
        !native_text_arg(args[1], &def_name) ||
        !native_symbol_arg(a, args[2], &start_nt)) {
        return native_module_error(
            a, head,
            "__cetta_lib_gparse_gll_parse_shared expects filename, definition, start, and tokens");
    }
    cetta_lp_native_grammar_init(&grammar);
    error_buf[0] = '\0';
    if (!cetta_lp_native_grammar_load_file(&grammar, filename, def_name,
                                           error_buf, sizeof(error_buf))) {
        cetta_lp_native_grammar_free(&grammar);
        return native_module_error(
            a, head, error_buf[0] ? error_buf : "gparse grammar load failed");
    }
    {
        Atom *parsed =
            cetta_lp_native_gll_parse_shared(&grammar, start_nt, args[3], a,
                                             error_buf, sizeof(error_buf));
        cetta_lp_native_grammar_free(&grammar);
        if (!parsed) {
            return native_module_error(
                a, head, error_buf[0] ? error_buf : "gparse GLL shared parse failed");
        }
        return parsed;
    }

maybe_gll_recognize:
    if (!atom_is_symbol(head, "__cetta_lib_gparse_gll_recognize"))
        goto maybe_gll_recognize_token_file;
    if (nargs != 4 ||
        !native_text_arg(args[0], &filename) ||
        !native_text_arg(args[1], &def_name) ||
        !native_symbol_arg(a, args[2], &start_nt)) {
        return native_module_error(
            a, head,
            "__cetta_lib_gparse_gll_recognize expects filename, definition, start, and tokens");
    }
    cetta_lp_native_grammar_init(&grammar);
    error_buf[0] = '\0';
    if (!cetta_lp_native_grammar_load_file(&grammar, filename, def_name,
                                           error_buf, sizeof(error_buf))) {
        cetta_lp_native_grammar_free(&grammar);
        return native_module_error(
            a, head, error_buf[0] ? error_buf : "gparse grammar load failed");
    }
    {
        Atom *recognized =
            cetta_lp_native_gll_recognize(&grammar, start_nt, args[3], a,
                                          error_buf, sizeof(error_buf));
        cetta_lp_native_grammar_free(&grammar);
        if (!recognized) {
            return native_module_error(
                a, head, error_buf[0] ? error_buf : "gparse GLL recognize failed");
        }
        return recognized;
    }

maybe_gll_recognize_token_file:
    if (!atom_is_symbol(head, "__cetta_lib_gparse_gll_recognize_token_file"))
        goto maybe_gll_span_summary;
    if (nargs != 4 ||
        !native_text_arg(args[0], &filename) ||
        !native_text_arg(args[1], &def_name) ||
        !native_symbol_arg(a, args[2], &start_nt) ||
        !native_text_arg(args[3], &token_filename)) {
        return native_module_error(
            a, head,
            "__cetta_lib_gparse_gll_recognize_token_file expects filename, definition, start, and token filename");
    }
    cetta_lp_native_grammar_init(&grammar);
    error_buf[0] = '\0';
    if (!cetta_lp_native_grammar_load_file(&grammar, filename, def_name,
                                           error_buf, sizeof(error_buf))) {
        cetta_lp_native_grammar_free(&grammar);
        return native_module_error(
            a, head, error_buf[0] ? error_buf : "gparse grammar load failed");
    }
    {
        Atom *recognized =
            cetta_lp_native_gll_recognize_token_file(
                &grammar, start_nt, token_filename, a, error_buf, sizeof(error_buf));
        cetta_lp_native_grammar_free(&grammar);
        if (!recognized) {
            return native_module_error(
                a, head, error_buf[0] ? error_buf : "gparse GLL recognize token file failed");
        }
        return recognized;
    }

maybe_gll_span_summary:
    if (!atom_is_symbol(head, "__cetta_lib_gparse_gll_span_summary"))
        goto maybe_gll_span_summary_token_file;
    if (nargs != 4 ||
        !native_text_arg(args[0], &filename) ||
        !native_text_arg(args[1], &def_name) ||
        !native_symbol_arg(a, args[2], &start_nt)) {
        return native_module_error(
            a, head,
            "__cetta_lib_gparse_gll_span_summary expects filename, definition, start, and tokens");
    }
    cetta_lp_native_grammar_init(&grammar);
    error_buf[0] = '\0';
    if (!cetta_lp_native_grammar_load_file(&grammar, filename, def_name,
                                           error_buf, sizeof(error_buf))) {
        cetta_lp_native_grammar_free(&grammar);
        return native_module_error(
            a, head, error_buf[0] ? error_buf : "gparse grammar load failed");
    }
    {
        Atom *summary =
            cetta_lp_native_gll_span_summary(&grammar, start_nt, args[3], a,
                                             error_buf, sizeof(error_buf));
        cetta_lp_native_grammar_free(&grammar);
        if (!summary) {
            return native_module_error(
                a, head, error_buf[0] ? error_buf : "gparse GLL span summary failed");
        }
        return summary;
    }

maybe_gll_span_summary_token_file:
    if (!atom_is_symbol(head, "__cetta_lib_gparse_gll_span_summary_token_file"))
        goto maybe_gll_forest_summary;
    if (nargs != 4 ||
        !native_text_arg(args[0], &filename) ||
        !native_text_arg(args[1], &def_name) ||
        !native_symbol_arg(a, args[2], &start_nt) ||
        !native_text_arg(args[3], &token_filename)) {
        return native_module_error(
            a, head,
            "__cetta_lib_gparse_gll_span_summary_token_file expects filename, definition, start, and token filename");
    }
    cetta_lp_native_grammar_init(&grammar);
    error_buf[0] = '\0';
    if (!cetta_lp_native_grammar_load_file(&grammar, filename, def_name,
                                           error_buf, sizeof(error_buf))) {
        cetta_lp_native_grammar_free(&grammar);
        return native_module_error(
            a, head, error_buf[0] ? error_buf : "gparse grammar load failed");
    }
    {
        Atom *summary =
            cetta_lp_native_gll_span_summary_token_file(
                &grammar, start_nt, token_filename, a, error_buf, sizeof(error_buf));
        cetta_lp_native_grammar_free(&grammar);
        if (!summary) {
            return native_module_error(
                a, head, error_buf[0] ? error_buf : "gparse GLL span summary token file failed");
        }
        return summary;
    }

maybe_gll_forest_summary:
    if (!atom_is_symbol(head, "__cetta_lib_gparse_gll_forest_summary"))
        goto maybe_gll_forest_summary_token_file;
    if (nargs != 4 ||
        !native_text_arg(args[0], &filename) ||
        !native_text_arg(args[1], &def_name) ||
        !native_symbol_arg(a, args[2], &start_nt)) {
        return native_module_error(
            a, head,
            "__cetta_lib_gparse_gll_forest_summary expects filename, definition, start, and tokens");
    }
    cetta_lp_native_grammar_init(&grammar);
    error_buf[0] = '\0';
    if (!cetta_lp_native_grammar_load_file(&grammar, filename, def_name,
                                           error_buf, sizeof(error_buf))) {
        cetta_lp_native_grammar_free(&grammar);
        return native_module_error(
            a, head, error_buf[0] ? error_buf : "gparse grammar load failed");
    }
    {
        Atom *summary =
            cetta_lp_native_gll_forest_summary(&grammar, start_nt, args[3], a,
                                               error_buf, sizeof(error_buf));
        cetta_lp_native_grammar_free(&grammar);
        if (!summary) {
            return native_module_error(
                a, head, error_buf[0] ? error_buf : "gparse GLL forest summary failed");
        }
        return summary;
    }

maybe_gll_forest_summary_token_file:
    if (!atom_is_symbol(head, "__cetta_lib_gparse_gll_forest_summary_token_file"))
        goto maybe_gll_forest_signature;
    if (nargs != 4 ||
        !native_text_arg(args[0], &filename) ||
        !native_text_arg(args[1], &def_name) ||
        !native_symbol_arg(a, args[2], &start_nt) ||
        !native_text_arg(args[3], &token_filename)) {
        return native_module_error(
            a, head,
            "__cetta_lib_gparse_gll_forest_summary_token_file expects filename, definition, start, and token filename");
    }
    cetta_lp_native_grammar_init(&grammar);
    error_buf[0] = '\0';
    if (!cetta_lp_native_grammar_load_file(&grammar, filename, def_name,
                                           error_buf, sizeof(error_buf))) {
        cetta_lp_native_grammar_free(&grammar);
        return native_module_error(
            a, head, error_buf[0] ? error_buf : "gparse grammar load failed");
    }
    {
        Atom *summary =
            cetta_lp_native_gll_forest_summary_token_file(
                &grammar, start_nt, token_filename, a, error_buf, sizeof(error_buf));
        cetta_lp_native_grammar_free(&grammar);
        if (!summary) {
            return native_module_error(
                a, head, error_buf[0] ? error_buf : "gparse GLL forest summary token file failed");
        }
        return summary;
    }

maybe_gll_forest_signature:
    if (!atom_is_symbol(head, "__cetta_lib_gparse_gll_forest_signature"))
        goto maybe_gll_forest_signature_digest;
    if (nargs != 4 ||
        !native_text_arg(args[0], &filename) ||
        !native_text_arg(args[1], &def_name) ||
        !native_symbol_arg(a, args[2], &start_nt)) {
        return native_module_error(
            a, head,
            "__cetta_lib_gparse_gll_forest_signature expects filename, definition, start, and tokens");
    }
    cetta_lp_native_grammar_init(&grammar);
    error_buf[0] = '\0';
    if (!cetta_lp_native_grammar_load_file(&grammar, filename, def_name,
                                           error_buf, sizeof(error_buf))) {
        cetta_lp_native_grammar_free(&grammar);
        return native_module_error(
            a, head, error_buf[0] ? error_buf : "gparse grammar load failed");
    }
    {
        Atom *signature =
            cetta_lp_native_gll_forest_signature(&grammar, start_nt, args[3], a,
                                                 error_buf, sizeof(error_buf));
        cetta_lp_native_grammar_free(&grammar);
        if (!signature) {
            return native_module_error(
                a, head, error_buf[0] ? error_buf : "gparse GLL forest signature failed");
        }
        return signature;
    }

maybe_gll_forest_signature_digest:
    if (!atom_is_symbol(head, "__cetta_lib_gparse_gll_forest_signature_digest"))
        goto maybe_gll_forest_signature_digest_token_file;
    if (nargs != 4 ||
        !native_text_arg(args[0], &filename) ||
        !native_text_arg(args[1], &def_name) ||
        !native_symbol_arg(a, args[2], &start_nt)) {
        return native_module_error(
            a, head,
            "__cetta_lib_gparse_gll_forest_signature_digest expects filename, definition, start, and tokens");
    }
    cetta_lp_native_grammar_init(&grammar);
    error_buf[0] = '\0';
    if (!cetta_lp_native_grammar_load_file(&grammar, filename, def_name,
                                           error_buf, sizeof(error_buf))) {
        cetta_lp_native_grammar_free(&grammar);
        return native_module_error(
            a, head, error_buf[0] ? error_buf : "gparse grammar load failed");
    }
    {
        Atom *digest =
            cetta_lp_native_gll_forest_signature_digest(
                &grammar, start_nt, args[3], a, error_buf, sizeof(error_buf));
        cetta_lp_native_grammar_free(&grammar);
        if (!digest) {
            return native_module_error(
                a, head, error_buf[0] ? error_buf : "gparse GLL forest signature digest failed");
        }
        return digest;
    }

maybe_gll_forest_signature_digest_token_file:
    if (!atom_is_symbol(head, "__cetta_lib_gparse_gll_forest_signature_digest_token_file"))
        goto maybe_gll_forest_data;
    if (nargs != 4 ||
        !native_text_arg(args[0], &filename) ||
        !native_text_arg(args[1], &def_name) ||
        !native_symbol_arg(a, args[2], &start_nt) ||
        !native_text_arg(args[3], &token_filename)) {
        return native_module_error(
            a, head,
            "__cetta_lib_gparse_gll_forest_signature_digest_token_file expects filename, definition, start, and token filename");
    }
    cetta_lp_native_grammar_init(&grammar);
    error_buf[0] = '\0';
    if (!cetta_lp_native_grammar_load_file(&grammar, filename, def_name,
                                           error_buf, sizeof(error_buf))) {
        cetta_lp_native_grammar_free(&grammar);
        return native_module_error(
            a, head, error_buf[0] ? error_buf : "gparse grammar load failed");
    }
    {
        Atom *digest =
            cetta_lp_native_gll_forest_signature_digest_token_file(
                &grammar, start_nt, token_filename, a, error_buf, sizeof(error_buf));
        cetta_lp_native_grammar_free(&grammar);
        if (!digest) {
            return native_module_error(
                a, head, error_buf[0] ? error_buf : "gparse GLL forest signature digest token file failed");
        }
        return digest;
    }

maybe_gll_forest_data:
    if (!atom_is_symbol(head, "__cetta_lib_gparse_gll_forest_data"))
        return NULL;
    if (nargs != 4 ||
        !native_text_arg(args[0], &filename) ||
        !native_text_arg(args[1], &def_name) ||
        !native_symbol_arg(a, args[2], &start_nt)) {
        return native_module_error(
            a, head,
            "__cetta_lib_gparse_gll_forest_data expects filename, definition, start, and tokens");
    }
    cetta_lp_native_grammar_init(&grammar);
    error_buf[0] = '\0';
    if (!cetta_lp_native_grammar_load_file(&grammar, filename, def_name,
                                           error_buf, sizeof(error_buf))) {
        cetta_lp_native_grammar_free(&grammar);
        return native_module_error(
            a, head, error_buf[0] ? error_buf : "gparse grammar load failed");
    }
    {
        Atom *forest =
            cetta_lp_native_gll_forest_data(&grammar, start_nt, args[3], a,
                                            error_buf, sizeof(error_buf));
        cetta_lp_native_grammar_free(&grammar);
        if (!forest) {
            return native_module_error(
                a, head, error_buf[0] ? error_buf : "gparse GLL forest data failed");
        }
        return forest;
    }
}

/* A langdef native answers data: a parse, a forest, a handle, an
 * inspection or a refusal.  It reports that answer as a completed value, so
 * no dialect interprets it again.  Interpretation in the library is
 * explicit, never implied by a constructor that shares its name with a
 * program's equation. */
static bool langdef_module_call(CettaLibraryContext *ctx, Space *space,
                                Arena *a, Atom *head, Atom **args,
                                uint32_t nargs, CettaCallOutcome *out) {
    Atom *result =
        cetta_langdef_module_dispatch(ctx, space, a, head, args, nargs);
    if (!result)
        return false;
    *out = cetta_call_completed_value(result);
    return true;
}

/* A TPTP native answers data as a langdef native does: a read, a printed
 * text, a reader or a refusal, as a completed value. */
static bool tptp_module_call(CettaLibraryContext *ctx, Space *space,
                             Arena *a, Atom *head, Atom **args,
                             uint32_t nargs, CettaCallOutcome *out) {
    Atom *result = cetta_tptp_module_dispatch(ctx, space, a, head, args, nargs);
    if (!result)
        return false;
    *out = cetta_call_completed_value(result);
    return true;
}

static bool hol_module_call(CettaLibraryContext *ctx, Space *space,
                            Arena *arena, Atom *head, Atom **args,
                            uint32_t nargs, CettaCallOutcome *out) {
    Atom *result = cetta_hol_dispatch(ctx, space, arena, head, args, nargs);
    if (!result) return false;
    *out = cetta_call_completed_value(result);
    return true;
}

static bool holm_module_call(CettaLibraryContext *ctx, Space *space,
                             Arena *arena, Atom *head, Atom **args,
                             uint32_t nargs, CettaCallOutcome *out) {
    Atom *result = cetta_holm_dispatch(ctx, space, arena, head, args, nargs);
    if (!result) return false;
    *out = cetta_call_completed_value(result);
    return true;
}

static bool mgm_module_call(CettaLibraryContext *ctx, Space *space,
                            Arena *arena, Atom *head, Atom **args,
                            uint32_t nargs, CettaCallOutcome *out) {
    Atom *result = cetta_mgm_dispatch(ctx, space, arena, head, args, nargs);
    if (!result) return false;
    *out = cetta_call_completed_value(result);
    return true;
}

static bool mm0_module_call(CettaLibraryContext *ctx, Space *space,
                            Arena *arena, Atom *head, Atom **args,
                            uint32_t nargs, CettaCallOutcome *out) {
    Atom *result = cetta_mm0_dispatch(ctx, space, arena, head, args, nargs);
    if (!result) return false;
    *out = cetta_call_completed_value(result);
    return true;
}

static bool lean_module_call(CettaLibraryContext *ctx, Space *space,
                             Arena *arena, Atom *head, Atom **args,
                             uint32_t nargs, CettaCallOutcome *out) {
    Atom *result = cetta_lean_dispatch(ctx, space, arena, head, args, nargs);
    if (!result) return false;
    *out = cetta_call_completed_value(result);
    return true;
}

/* Every operation of the module speaks the term language. */
static bool native_module_every_operation(const Atom *head) {
    (void)head;
    return true;
}

/* The operations answering PeTTa values: langdef's text <-> codepoints. */
static bool langdef_text_operation(const Atom *head) {
    return atom_is_symbol((Atom *)head, "__cetta_lib_langdef_codepoints_symbol") ||
           atom_is_symbol((Atom *)head, "__cetta_lib_langdef_codepoints_string") ||
           atom_is_symbol((Atom *)head, "__cetta_lib_langdef_symbol_codepoints");
}

static const CettaNativeBuiltinModule g_native_modules[] = {
    {"binary", CETTA_NATIVE_IMPORT_BINARY, NULL, "binary:", cetta_binary_module_call, NULL},
    {"heap", CETTA_NATIVE_IMPORT_HEAP, NULL, "heap:", cetta_heap_module_call, NULL},
    {"dag", CETTA_NATIVE_IMPORT_DAG, NULL, "dag:", cetta_dag_module_call, NULL},
    {"syntax", CETTA_NATIVE_IMPORT_SYNTAX, NULL, "syntax:", cetta_syntax_module_call, NULL},
    {"work", CETTA_NATIVE_IMPORT_WORK, NULL, "work:", cetta_work_module_call,
     "work-new work-take work-budget work-cancel work-record work-route work-count work-exists work:then work:view work:select work:replace"},
    {"gparse", CETTA_NATIVE_IMPORT_GPARSE, gparse_dispatch, NULL, NULL, NULL},
    /* Language definitions and parser trees retain their authored
     * constructors; its text operations answer PeTTa sequences. */
    {"langdef", CETTA_NATIVE_IMPORT_LANGDEF, NULL, NULL, langdef_module_call, NULL,
     langdef_text_operation},
    {"pat", CETTA_NATIVE_IMPORT_PAT, NULL, "pat:", cetta_pattern_module_call, NULL},
    {"hol", CETTA_NATIVE_IMPORT_HOL, NULL, "__cetta_lib_hol_", cetta_hol_module_call, NULL},
    {"set", CETTA_NATIVE_IMPORT_SET, NULL, "__cetta_lib_set_", cetta_hol_module_call, NULL},
    {"holkernel", CETTA_NATIVE_IMPORT_HOL_KERNEL, NULL, "__cetta_lib_hol_", hol_module_call, NULL},
    {"mm0kernel", CETTA_NATIVE_IMPORT_MM0_KERNEL, NULL, "__cetta_lib_mm0_", mm0_module_call, NULL},
    {"lib_transform", CETTA_NATIVE_IMPORT_TRANSFORM, NULL, "tf:", cetta_eval_transform_module_call,
     "tf:run tf:split tf:propose tf:inst tf:fire tf:fire-into tf:saturate tf:prepare-view"},
    {"holmodule", CETTA_NATIVE_IMPORT_HOLM, NULL, "__cetta_lib_holm_", holm_module_call, NULL},
    {"mgmodule", CETTA_NATIVE_IMPORT_MGM, NULL, "__cetta_lib_mgm_", mgm_module_call, NULL},
    {"seal", CETTA_NATIVE_IMPORT_SEAL, NULL, "__cetta_lib_seal_", cetta_seal_module_call, NULL},
    {"interaction", CETTA_NATIVE_IMPORT_INTERACTION, NULL, "__cetta_lib_interaction_",
     cetta_interaction_module_call, NULL},
    {"megalodon", CETTA_NATIVE_IMPORT_MEGALODON, NULL, "__cetta_lib_megalodon_",
     cetta_megalodon_module_call, NULL},
    /* Keyed by name: no bit of the import mask, which has none free; the
     * module answers once lib/tcalc.metta is imported (native_module_loaded). */
    {"tcalc", 0u, NULL, "__cetta_lib_tcalc_", cetta_tcalc_module_call, NULL},
    /* Keyed by name too: it answers once lib/tptp.metta is imported.  Its
     * values are CeTTa's term language, as langdef's are. */
    {"tptp", 0u, NULL, "__cetta_lib_tptp_", tptp_module_call, NULL,
     native_module_every_operation},
    /* Keyed by name: each compiled language's stage modules
     * (native/compiled_languages.h), answering once its library is imported. */
#define X(ID, PREFIX) {#ID, 0u, NULL, PREFIX, cetta_compiled_stages_##ID, NULL, native_module_every_operation},
    CETTA_COMPILED_STAGE_MODULES
#undef X
    /* Keyed by name: answers once lib/lib_lean.metta is imported. */
    {"lib_lean", 0u, NULL, "__cetta_lib_lean_", lean_module_call, NULL},
#if CETTA_BUILD_WITH_DURABLE
    {"supervise", CETTA_NATIVE_IMPORT_SUPERVISE, cetta_supervise_dispatch, "__cetta_lib_supervise_", NULL, NULL},
#endif
};

bool cetta_native_module_catalog_valid(CettaLibraryMask authored_mask) {
    CettaLibraryMask seen = authored_mask;
    const CettaLibraryMask crypto = UINT64_C(1) << 34;
    if (seen & crypto)
        return false;
    seen |= crypto;
    for (size_t i = 0; i < sizeof(g_native_modules) / sizeof(g_native_modules[0]); ++i) {
        const CettaNativeBuiltinModule *module = &g_native_modules[i];
        if (!module->name || !module->name[0])
            return false;
        for (size_t j = 0; j < i; ++j)
            if (strcmp(module->name, g_native_modules[j].name) == 0)
                return false;
        CettaLibraryMask bit = module->import_bit;
        /* A name-only module is dispatched through the loaded-module
         * table. No subset of the import mask may enable it. */
        if (!bit) {
            if (!module->call || !module->head_prefix || !module->head_prefix[0] ||
                module->dispatch || module->builtin_words)
                return false;
            continue;
        }
        if ((bit & (bit - 1)) || (seen & bit))
            return false;
        seen |= bit;
    }
    return true;
}

enum {
    NATIVE_MODULE_COUNT =
        (int)(sizeof(g_native_modules) / sizeof(g_native_modules[0])),
};
_Static_assert(NATIVE_MODULE_COUNT <= 32,
               "a set of modules is one 32-bit mask, a bit per descriptor");

/* Whether a module of MOD's name was loaded: MOD's bit of the context's
 * record of them, which cetta_native_modules_note_loaded keeps. */
static bool native_module_loaded(const CettaLibraryContext *ctx,
                                 const CettaNativeBuiltinModule *mod) {
    return ctx && mod &&
           ((ctx->native_modules_loaded >> (mod - g_native_modules)) & 1u) != 0u;
}

/* The native modules a loaded module names: a module of the name NAME is
 * loaded when a loaded module's display name is NAME, or when a loaded
 * module of Relay's lists the file NAME. */
void cetta_native_modules_note_loaded(CettaLibraryContext *ctx) {
    if (!ctx)
        return;
    uint32_t loaded = 0u;
    for (uint32_t i = 0u; i < (uint32_t)NATIVE_MODULE_COUNT; i++)
        if (g_native_modules[i].name &&
            cetta_relay_file_loaded(ctx, g_native_modules[i].name))
            loaded |= UINT32_C(1) << i;
    for (uint32_t m = 0u; m < ctx->loaded_module_len; m++) {
        const char *name = ctx->loaded_modules[m]->display_name;
        for (uint32_t i = 0u; i < (uint32_t)NATIVE_MODULE_COUNT; i++) {
            if (g_native_modules[i].name &&
                strcmp(name, g_native_modules[i].name) == 0)
                loaded |= UINT32_C(1) << i;
        }
    }
    ctx->native_modules_loaded = loaded;
}

uint64_t cetta_native_module_available_mask(const CettaLibraryContext *ctx,
    uint64_t active_mask, uint64_t requested_mask) {
    if (!ctx) return 0u;
    uint64_t available = 0u;
    /* Each import bit belongs to one descriptor. A requested bit is
     * settled even when its module is unavailable. */
    for (size_t i = 0;
         requested_mask && i < sizeof(g_native_modules) / sizeof(*g_native_modules);
         i++) {
        const CettaNativeBuiltinModule *module = &g_native_modules[i];
        if (!(requested_mask & module->import_bit))
            continue;
        if ((active_mask & module->import_bit) || native_module_loaded(ctx, module))
            available |= module->import_bit;
        requested_mask &= ~module->import_bit;
    }
    return available;
}

/* ── Builtin words ─────────────────────────────────────────────────────────
 * A module lists the evaluator controls its import enables (builtin_words).
 * Each listed word is resolved once, when the table below is made, to its
 * owners: the modules listing it, one bit per descriptor.  A check then
 * finds the word by one probe, bounded by the longest listed word, and asks
 * only whether one of its owners is imported or loaded. */

/* The next word of a module's list at *CURSOR, as the list separates them
 * (by spaces), with its length; NULL at the list's end. */
static const char *native_builtin_word_next(const char **cursor,
                                            size_t *length) {
    const char *word = *cursor;
    if (!word || !*word)
        return NULL;
    *length = strcspn(word, " ");
    const char *next = word + *length;
    while (*next == ' ') next++;
    *cursor = next;
    return word;
}

/* The modules listing NAME, of LENGTH bytes, read from the lists
 * themselves: what the table answers by one probe. */
static uint32_t native_builtin_word_owners_listed(const char *name,
                                                  size_t length) {
    uint32_t owners = 0u;
    for (uint32_t i = 0u; i < (uint32_t)NATIVE_MODULE_COUNT; i++) {
        const char *cursor = g_native_modules[i].builtin_words;
        const char *word;
        size_t word_length;
        while ((word = native_builtin_word_next(&cursor, &word_length)))
            if (word_length == length && memcmp(word, name, length) == 0)
                owners |= UINT32_C(1) << i;
    }
    return owners;
}

/* A power of two; the table is complete while the listed words fill at most
 * half of it. */
enum { NATIVE_BUILTIN_WORD_SLOTS = 64 };

typedef struct {
    /* Open addressing by the word's hash.  A word points into its module's
     * list; NULL marks an empty slot. */
    struct {
        const char *word;
        size_t length;
        uint32_t owners;
    } slots[NATIVE_BUILTIN_WORD_SLOTS];
    size_t longest;
    /* The first bytes of the listed words, one bit each: a name beginning
     * with any other byte is no listed word. */
    uint64_t first[4];
    /* Every listed word found room.  Otherwise a check reads the lists. */
    bool complete;
} NativeBuiltinWords;

static NativeBuiltinWords g_native_builtin_words;
static pthread_once_t g_native_builtin_words_once = PTHREAD_ONCE_INIT;
static atomic_bool g_native_builtin_words_ready;

static size_t native_builtin_word_home(const char *bytes, size_t length) {
    uint64_t h = UINT64_C(0xcbf29ce484222325);
    for (size_t i = 0u; i < length; i++)
        h = (h ^ (unsigned char)bytes[i]) * UINT64_C(0x100000001b3);
    return (size_t)(h ^ (h >> 29)) & (NATIVE_BUILTIN_WORD_SLOTS - 1u);
}

static void native_builtin_words_make(void) {
    NativeBuiltinWords *words = &g_native_builtin_words;
    size_t placed = 0u;
    words->complete = true;
    for (uint32_t i = 0u; i < (uint32_t)NATIVE_MODULE_COUNT; i++) {
        const char *cursor = g_native_modules[i].builtin_words;
        const char *word;
        size_t length;
        while ((word = native_builtin_word_next(&cursor, &length))) {
            size_t at = native_builtin_word_home(word, length);
            while (words->slots[at].word &&
                   (words->slots[at].length != length ||
                    memcmp(words->slots[at].word, word, length) != 0))
                at = (at + 1u) & (NATIVE_BUILTIN_WORD_SLOTS - 1u);
            if (!words->slots[at].word) {
                if (placed == NATIVE_BUILTIN_WORD_SLOTS / 2u) {
                    words->complete = false;
                    continue;
                }
                placed++;
                words->slots[at].word = word;
                words->slots[at].length = length;
            }
            words->slots[at].owners |= UINT32_C(1) << i;
            if (length > words->longest)
                words->longest = length;
            unsigned char first = length ? (unsigned char)word[0] : 0u;
            words->first[first >> 6] |= UINT64_C(1) << (first & 63u);
        }
    }
    atomic_store_explicit(&g_native_builtin_words_ready, true,
                          memory_order_release);
}

/* The modules listing NAME among their builtin words. */
static uint32_t native_builtin_word_owners(const char *name) {
    if (!atomic_load_explicit(&g_native_builtin_words_ready,
                              memory_order_acquire))
        pthread_once(&g_native_builtin_words_once, native_builtin_words_make);
    const NativeBuiltinWords *words = &g_native_builtin_words;
    if (!words->complete)
        return native_builtin_word_owners_listed(name, strlen(name));
    unsigned char first = (unsigned char)name[0];
    if (((words->first[first >> 6] >> (first & 63u)) & 1u) == 0u)
        return 0u;
    size_t length = 0u;
    while (name[length]) {
        if (++length > words->longest)
            return 0u;
    }
    for (size_t at = native_builtin_word_home(name, length);;
         at = (at + 1u) & (NATIVE_BUILTIN_WORD_SLOTS - 1u)) {
        if (!words->slots[at].word)
            return 0u;
        if (words->slots[at].length == length &&
            memcmp(words->slots[at].word, name, length) == 0)
            return words->slots[at].owners;
    }
}

/* A word is enabled when a module listing it is imported (its bit of
 * ACTIVE_MASK) or loaded, at the moment of the call: a module loaded later
 * in a session enables its words from then on. */
bool cetta_native_module_builtin_enabled(CettaLibraryContext *ctx,
    uint64_t active_mask, const char *name) {
    if (!ctx || !name) return false;
    for (uint32_t owners = native_builtin_word_owners(name); owners;
         owners &= owners - 1u) {
        const CettaNativeBuiltinModule *module =
            &g_native_modules[__builtin_ctz(owners)];
        if ((active_mask & module->import_bit) || native_module_loaded(ctx, module))
            return true;
    }
    return false;
}

const CettaNativeBuiltinModule *cetta_native_module_lookup(const char *name) {
    uint32_t i;

    if (!name)
        return NULL;
    for (i = 0; i < sizeof(g_native_modules) / sizeof(g_native_modules[0]); i++) {
        if (strcmp(g_native_modules[i].name, name) == 0)
            return &g_native_modules[i];
    }
    return NULL;
}

/* The PeTTa lane, where a term-language module's values cross between
 * PeTTa values and terms. */
static bool native_module_petta_lane(void) {
    return eval_current_language_id &&
           eval_current_language_id() == CETTA_LANGUAGE_PETTA;
}

/* The arguments as terms: only one holding a cell changes. */
static Atom **native_module_term_arguments(Arena *a, Atom **args,
                                           uint32_t nargs) {
    Atom **terms = NULL;
    for (uint32_t index = 0u; index < nargs; index++) {
        Atom *term = args[index] &&
                atom_structural_may_have_list_carrier(args[index])
            ? petta_semantics_term_export(a, args[index]) : args[index];
        if (!term)
            return args;
        if (term != args[index] && !terms) {
            terms = arena_alloc(a, sizeof(Atom *) * nargs);
            if (!terms)
                return args;
            memcpy(terms, args, sizeof(Atom *) * index);
        }
        if (terms)
            terms[index] = term;
    }
    return terms ? terms : args;
}

static Atom *native_module_petta_value(Arena *a, Atom *term) {
    Atom *value = petta_semantics_term_import(a, term);
    return value ? value : term;
}

/* A frontier's term holds its answers, and each comes back on its own. */
static void native_module_petta_outcome(Arena *a, CettaCallOutcome *out) {
    if (out->kind != CETTA_CALL_VALUE || !out->term)
        return;
    if (!cetta_call_result_is_frontier(out->result_form)) {
        out->term = native_module_petta_value(a, out->term);
        return;
    }
    Atom *frontier = out->term;
    if (frontier->kind != ATOM_EXPR)
        return;
    Atom **answers = NULL;
    for (CettaExprIndex index = 0u; index < frontier->expr.len; index++) {
        Atom *answer = native_module_petta_value(a, frontier->expr.elems[index]);
        if (answer != frontier->expr.elems[index] && !answers) {
            answers = arena_alloc(a, sizeof(Atom *) * frontier->expr.len);
            if (!answers)
                return;
            memcpy(answers, frontier->expr.elems, sizeof(Atom *) * index);
        }
        if (answers)
            answers[index] = answer;
    }
    if (answers) {
        Atom *rebuilt = atom_expr(a, answers, frontier->expr.len);
        if (rebuilt)
            out->term = rebuilt;
    }
}

/* The modules a call's head may reach, in table order: each whose prefix
 * begins the head's name, and each that keeps its ordinary dispatch policy
 * (no prefix).  A symbol's spelling is fixed for its table, so a thread reads
 * it once per symbol and keeps the mask. */
typedef struct {
    uint64_t table;
    SymbolId head;
    uint32_t candidates;
} NativeModuleCandidates;

static uint32_t native_module_candidates(const Atom *head) {
    bool named = head && head->kind == ATOM_SYMBOL && g_symbols;
    uint64_t table = named ? symbol_table_instance_id(g_symbols) : 0u;
    static _Thread_local NativeModuleCandidates memo[256];
    NativeModuleCandidates *slot = named ? &memo[atom_symbol_current_id(head) & 255u] : NULL;
    if (slot && slot->table == table && slot->head == atom_symbol_current_id(head))
        return slot->candidates;
    const char *name = named ? symbol_bytes(g_symbols, atom_symbol_current_id(head)) : NULL;
    uint32_t candidates = 0u;
    for (uint32_t i = 0u; i < (uint32_t)NATIVE_MODULE_COUNT; i++) {
        const char *prefix = g_native_modules[i].head_prefix;
        if (!prefix || (name && strncmp(name, prefix, strlen(prefix)) == 0))
            candidates |= UINT32_C(1) << i;
    }
    if (slot && name)
        *slot = (NativeModuleCandidates){table, atom_symbol_current_id(head), candidates};
    return candidates;
}

/* A module's operation on HEAD: the modules the session loaded (or
 * ACTIVE_MASK names); with EVERY, each module whose prefix begins HEAD's
 * name, loaded or not, for a call made with no session. */
static bool native_module_call(struct CettaLibraryContext *ctx,
                               Space *space, Arena *a,
                               Atom *head, Atom **args, uint32_t nargs,
                               uint64_t active_mask, bool every, CettaCallOutcome *out) {
    for (uint32_t candidates = native_module_candidates(head); candidates;
         candidates &= candidates - 1u) {
        const CettaNativeBuiltinModule *mod =
            &g_native_modules[__builtin_ctz(candidates)];
        Atom *result;
        if (every && !mod->head_prefix) continue;
        if (!every && (active_mask & mod->import_bit) == 0 &&
            !native_module_loaded(ctx, mod))
            continue;
        bool petta_terms = mod->term_language && native_module_petta_lane();
        bool petta_answers = petta_terms && mod->term_language(head);
        Atom **module_args = petta_terms
            ? native_module_term_arguments(a, args, nargs) : args;
        if (mod->call && mod->call(ctx, space, a, head, module_args, nargs, out)) {
            if (petta_answers)
                native_module_petta_outcome(a, out);
            return true;
        }
        result = mod->dispatch
            ? mod->dispatch(ctx, space, a, head, module_args, nargs) : NULL;
        if (result) {
            *out = cetta_call_value(
                petta_answers ? native_module_petta_value(a, result) : result);
            return true;
        }
    }
    return false;
}

bool cetta_native_module_call_active(struct CettaLibraryContext *ctx,
                                          Space *space, Arena *a,
                                          Atom *head, Atom **args, uint32_t nargs,
                                     uint64_t active_mask, CettaCallOutcome *out) {
    return native_module_call(ctx, space, a, head, args, nargs, active_mask, false, out);
}

bool cetta_native_module_call_named(struct CettaLibraryContext *ctx, Arena *a,
                                    Atom *head, Atom **args, uint32_t nargs,
                                    CettaCallOutcome *out) {
    return native_module_call(ctx, NULL, a, head, args, nargs, 0u, true, out);
}

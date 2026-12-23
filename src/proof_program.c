/* Specialize a higher-order proof procedure on symbolic operands. The
 * PeTTa evaluator and the Transform interpreter run the two sources
 * independently. Interpreting an answer at a concrete tuple of operands
 * is the kernel's own operation on its own values. */
#include "proof_program.h"
#include "runtime_names.h"
#include "runtime_session.h"
#include "runtime_prelude.h"
#include "parser.h"
#include "native/tcalc/tcalc_binder.h"
#include "native/tcalc/tcalc_cursor.h"
#include "native/tcalc/tcalc_derivation.h"
#include "native/tcalc/tcalc_formation.h"
#include "native/tcalc/tcalc_pool.h"
#include "native/tcalc/tcalc_syntax.h"
#include "native/tcalc/tcalc_term_memo.h"
#include "runtime/generated/proof_programs.inc"

#include <stdlib.h>
#include <string.h>

static TcTerm text(TcTerms *t, const char *name) {
    return tc_string(t, name, strlen(name));
}

/* Both interpreters produce terms over this signature. Interning the
 * names once also distinguishes an operation from an intermediate
 * call that the authoring language still needs to evaluate. */
static bool vocabulary(TcTerms *t, const CettaProofLanguage *language, TcTermMemo *names) {
    for (size_t i = PROOF_OPERATIONS; i < language->symbols; ++i) {
        const char *name = language->operations[i].name;
        if (!name) continue;
        TcTerm id = text(t, name);
        if (!id || tc_memo_get(names, id)) return false;
        tc_memo_put(names, id, (uint32_t)i);
        if (tc_memo_get(names, id) != i) return false;
    }
    return true;
}

typedef struct Scope {
    char sort;
    const struct Scope *outer;
} Scope;

/* The answer to one question, while it is read. */
typedef struct {
    CettaProofProgram *program;
    const CettaProofLanguage *language;
    const TcTermMemo *names;
    const CettaProofQuestion *question;
} Answer;

/* An answer can name the operands of its own question only. */
static bool foreign(const Answer *a, const char *name) {
    bool operand = false;
    for (size_t i = 0; i < a->language->count; ++i) {
        const CettaProofQuestion *q = a->language->questions+i;
        for (unsigned j = 0; j < 6 && q->fields[j]; ++j) {
            if (strcmp(q->fields[j] + (*q->fields[j] == '^'), name)) continue;
            if (q == a->question) return false;
            operand = true;
        }
    }
    return operand;
}

static bool inspect(const Answer *, TcTerm, char, const Scope *);

/* Keep curried parameters as nested binders. A callback can refer to
 * either input and to values captured outside the call. */
static bool inspect_function(const Answer *a, TcTerm term, const char **signature,
                             const Scope *scope) {
    CettaProofProgram *p = a->program;
    const char *sig = *signature;
    TcChildren binder = tc_children(p->terms, term);
    if (!sig[0] || sig[1] != '-' || sig[2] != '>' || !sig[3] ||
        tc_binder_tag(p->terms, term) != TC_BINDER_LAMBDA || binder.count != 2) return false;
    p->nodes[term] = (CettaProofNode){PROOF_SCOPE, 1, binder.start+1};
    TcTerm body = tc_child(binder, 1);
    Scope inner = {sig[0], scope};
    *signature = sig+3;
    if (sig[4] != ')')
        return inspect_function(a, body, signature, &inner);
    *signature = sig+5;
    return inspect(a, body, sig[3], &inner);
}

/* Check once, before an observation can select an operation or index a
 * child. The context records the sort at each de Bruijn index. */
static bool inspect(const Answer *a, TcTerm term, char sort, const Scope *scope) {
    CettaProofProgram *p = a->program;
    TcTerms *t = p->terms;
    TcChildren args = tc_children(t, term);
    if (!args.count || args.count - 1 > UINT16_MAX) return false;
    TcTerm head = tc_child(args, 0);
    if (tc_binder_tag(t, term) == TC_BINDER_INDEX) {
        if (args.count != 2 || tc_kind(t, tc_child(args, 1)) != TC_INTEGER) return false;
        uint64_t index = (uint64_t)tc_value(t, tc_child(args, 1));
        if (index > UINT32_MAX) return false;
        for (uint32_t i = 0; scope && i < index; ++i) scope = scope->outer;
        if (!scope || scope->sort != sort) return false;
        p->nodes[term] = (CettaProofNode){PROOF_VARIABLE, 0, (uint32_t)index};
        return true;
    }
    uint32_t i = tc_memo_get(a->names, head);
    if (!i || foreign(a, a->language->operations[i].name)) return false;
    const char *sig = a->language->operations[i].signature;
    if (!sig || !*sig || *sig++ != sort) return false;
    p->nodes[term] = (CettaProofNode){(uint16_t)i, (uint16_t)(args.count-1), args.start+1};
    for (uint32_t j = 1; j < args.count; ++j) {
        TcTerm arg = tc_child(args, j);
        if (*sig == '(') {
            ++sig;
            if (!inspect_function(a, arg, &sig, scope)) return false;
        } else if (!*sig || !inspect(a, arg, *sig++, scope)) return false;
    }
    return !*sig;
}

static TcTerm constructor(TcTerms *t, const char *name, const TcTerm *args, size_t count) {
    TcTerm local[8], *items = count < 8 ? local : malloc((count+1)*sizeof(TcTerm));
    if (!items) return 0;
    items[0] = text(t, name);
    if (count) memcpy(items+1, args, count*sizeof(*args));
    TcTerm result = tc_expression(t, items, count+1);
    if (items != local) free(items);
    return result;
}

static TcTerm request(TcTerms *t, const CettaProofQuestion *q) {
    TcTerm fields[6];
    unsigned n = 0;
    while (n < 6 && q->fields[n]) {
        const char *field = q->fields[n];
        if (*field == '^') {
            TcTerm zero = tc_integer(t, 0);
            TcTerm x = tc_binding_form(t, TC_BINDER_INDEX, &zero, 1);
            TcTerm body = constructor(t, field+1, &x, 1);
            fields[n] = tc_binding_form(t, TC_BINDER_LAMBDA, &body, 1);
        } else fields[n] = constructor(t, field, NULL, 0);
        if (!fields[n++]) return 0;
    }
    TcTerm input = constructor(t, q->constructor, fields, n);
    return input ? constructor(t, q->function, &input, 1) : 0;
}

/* A formal parameter has the sort that its constructor declares at that
 * position, so a definition describes only its own language. A name has
 * the same sort in every question. */
static bool declare_parameters(TcTerms *t, TcProgram *program, const CettaProofLanguage *language) {
    TcBinder *binder = NULL;
    bool ok = true;
    for (size_t i = 0; ok && i < language->count; ++i) {
        const CettaProofQuestion *q = language->questions+i;
        TcTerm head = text(t, q->constructor);
        ok = head != 0;
        for (uint32_t j = 0; ok && j < 6 && q->fields[j]; ++j) {
            ProgramView declared = tc_program_view(program);
            const TcContextPort *position = tc_port(&declared, head, j, true);
            if (!position) continue;
            bool body = *q->fields[j] == '^';
            TcTerm name = text(t, q->fields[j]+body), sort = position->sort, domain = 0;
            ok = name && (!body ||
                (tc_function_scope(t, &binder, sort, 0, &domain, &sort) == TC_DECIDED_ADMITTED &&
                 tc_program_add_context_port(program, (TcContextPort){
                     .head=name, .equational=true, .sort=domain}) == TC_DECIDED_ADMITTED)) &&
                tc_program_add_constructor(program,
                    (TcConstructor){.head=name, .type=sort}) == TC_DECIDED_ADMITTED;
        }
    }
    tc_binder_free(binder);
    return ok;
}

static bool transform(CettaProofProgram *p, const CettaProofLanguage *language, const TcTermMemo *names,
                      const uint8_t *source, size_t size) {
    TcDeclarations d = {0};
    TcSyntaxError error = {0};
    TcProgram *program = tc_read_program(p->terms, (const char *)source, size, &d, &error);
    if (!program) return false;
    TcInterpretation how = {.step=TC_STEP_ONE, .ask=TC_ASK_AFTER_TELLS,
        .matches=TC_MATCHES_SYMMETRIC, .store=TC_STORE_MULTISET, .backend=TC_BACKEND_C,
        .observe=TC_OBSERVE_OUTCOMES, .budget=UINT64_MAX};
    bool ok = declare_parameters(p->terms, program, language);
    /* A finite specialization can include local definitions and
     * higher-order applications. Bound this phase by the source term
     * graph, independently of the size of the proof being checked. */
    size_t budget = tc_terms_extent(p->terms);
    for (size_t i = 0; ok && i < language->count; ++i) {
        TcTerm input = request(p->terms, language->questions+i);
        for (size_t left = budget; ok && left; --left) {
            TcOutcomes *next = input ? tc_successors(program, &how, &input, 1) : NULL;
            size_t count = 0;
            ok = next && tc_outcomes_finished(next) && tc_outcomes_complete_memory(next) &&
                 tc_outcomes_count(next) == 1;
            const TcTerm *answers = ok ? tc_outcome_atoms(next, 0, &count) : NULL;
            ok = answers && count == 1 && answers[0];
            if (ok) input = answers[0];
            if (next) tc_outcomes_free(next);
            if (!ok || !tc_length(p->terms, input)) break;
            TcTerm head = tc_item(p->terms, input, 0);
            if (tc_memo_get(names, head)) { p->answers[i] = input; break; }
        }
        ok = ok && p->answers[i];
    }
    tc_judgments_free(d.judgments);
    free(d.region);
    tc_program_free(program);
    return ok;
}

/* A MeTTa function under a binder has been applied to a formal name.
 * The private opening corresponding to it is local to this occurrence.
 * The one-variable spelling uses Bound. */
typedef struct Opening {
    const char *name;
    TcTerm variable;
    const struct Opening *outer;
} Opening;

static TcTerm read_value(TcTerms *t, Atom *value, const Opening *scope) {
    if (value->kind == ATOM_SYMBOL) {
        const char *name = atom_name_cstr(value);
        for (const Opening *o = scope; o; o = o->outer)
            if (!strcmp(o->name, name)) return o->variable;
        return constructor(t, name, NULL, 0);
    }
    if (value->kind != ATOM_EXPR || !value->expr.len || value->expr.elems[0]->kind != ATOM_SYMBOL)
        return 0;
    const char *name = atom_name_cstr(value->expr.elems[0]);
    size_t n = value->expr.len - 1;
    if (!strcmp(name, "Bind") && (n == 1 || n == 2)) {
        if (n == 2 && value->expr.elems[1]->kind != ATOM_SYMBOL) return 0;
        TcTerm x = tc_private_name(t);
        Opening o = {n == 2 ? atom_name_cstr(value->expr.elems[1]) : "Bound", x, scope};
        TcTerm body = x ? read_value(t, value->expr.elems[n], &o) : 0;
        return body ? tc_binder_capture(t, &x, 1, body) : 0;
    }
    TcTerm local[8], *args = n <= 8 ? local : malloc(n*sizeof(*args));
    if (!args) return 0;
    size_t i = 0;
    for (; i < n; ++i) {
        args[i] = read_value(t, value->expr.elems[i+1], scope);
        if (!args[i]) break;
    }
    TcTerm out = i == n ? constructor(t, name, args, n) : 0;
    if (args != local) free(args);
    return out;
}

static TcTerm evaluate(TcTerms *t, CettaRuntimeSession *s, Arena *a,
                       const CettaProofQuestion *q) {
    Atom *fields[7] = {atom_symbol(a, q->constructor)};
    unsigned n = 0;
    while (n < 6 && q->fields[n]) {
        const char *field = q->fields[n];
        fields[++n] = atom_symbol(a, *field == '^' ? field+1 : field);
    }
    Atom *parts[] = {atom_symbol(a, q->function), atom_expr(a, fields, n+1)};
    Atom *call = atom_expr(a, parts, 2);
    Arena receiver;
    arena_init(&receiver);
    EvalOutcome result;
    eval_outcome_init(&result);
    eval_top_with_registry_outcome(&s->space, &receiver, a, &s->registry, call, &result, NULL, NULL);
    TcTerm answer = result.completion == CETTA_EVAL_COMPLETE && result.results.len == 1 ?
        read_value(t, result.results.items[0], NULL) : 0;
    eval_outcome_free(&result);
    arena_free(&receiver);
    return answer;
}

static bool metta(CettaProofProgram *p, const CettaProofLanguage *language,
                  const uint8_t *source, size_t size) {
    /* A proof session consists of the ordinary scoped library followed
     * by one language. Both are embedded for use without a filesystem. */
    size_t prefix = proof_scoped_len;
    if (size > SIZE_MAX - prefix - 2 || memchr(source, 0, size)) return false;
    char *program = malloc(prefix + size + 2);
    if (!program) return false;
    memcpy(program, proof_scoped, prefix);
    program[prefix] = '\n';
    memcpy(program + prefix + 1, source, size);
    program[prefix + size + 1] = 0;
    CettaNameDomain names;
    if (!cetta_name_domain_try_init(&names)) { free(program); return false; }
    CettaNameContext active = cetta_name_domain_context(&names), saved = cetta_name_context_current();
    HashConsTable *hashcons = g_hashcons;
    g_hashcons = NULL;
    cetta_name_context_install(&active);
    /* A caller evaluating a document may have installed a reader bound
     * to its own term universe. Compile the procedure in its own session,
     * then resume reading the caller's document at the same position. */
    ParserDocumentBackendScope reader;
    parser_document_backend_enter(&reader, NULL);
    CettaRuntimeSession s = {0};
    Arena a;
    arena_init_detached(&a);
    bool ok = cetta_runtime_session_init(&s, &a, CETTA_LANGUAGE_PETTA, NULL);
    CettaEvalResources *rs = eval_resources_exchange(s.resources);
    CettaEvalGc *gc = eval_collector_exchange(eval_resources_collector(s.resources));
    CettaLibraryContext *lib = eval_exchange_library_context(&s.libraries);
    ok = ok && cetta_runtime_session_open_root(&s, &a) &&
         cetta_runtime_load_prelude(&s.space, &a, CETTA_LANGUAGE_PETTA, NULL);
    /* Install the same declaration plans a source import uses. Storing
     * atoms alone misses calls that pass a closure to another definition. */
    Atom *error = NULL;
    ok = ok && cetta_library_install_definitions(&s.libraries, &s.space,
        program, prefix + size + 1, &a, &error);
    for (size_t i = 0; ok && i < language->count; ++i) {
        p->answers[i] = evaluate(p->terms, &s, &a, language->questions+i);
        ok = p->answers[i] != 0;
    }
    free(program);
    cetta_runtime_session_dispose(&s);
    eval_exchange_library_context(lib);
    eval_resources_exchange(rs);
    eval_collector_exchange(gc);
    arena_free(&a);
    parser_document_backend_leave(&reader);
    cetta_name_context_install(&saved);
    g_hashcons = hashcons;
    cetta_name_domain_free(&names);
    return ok;
}

void cetta_proof_program_close(CettaProofProgram *p) {
    if (p->terms) tc_terms_free(p->terms);
    free(p->answers);
    free(p->nodes);
    *p = (CettaProofProgram){0};
}

bool cetta_proof_program_read(CettaProofProgram *p, CettaProofEngine engine,
                              const CettaProofLanguage *language, const uint8_t *source, size_t size) {
    if (!language || !source || !size || !language->count ||
        language->symbols > UINT16_MAX || !language->questions || !language->operations) return false;
    *p = (CettaProofProgram){.engine=engine, .terms=tc_terms_new(),
        .answers=calloc(language->count, sizeof(uint32_t))};
    TcTermMemo names = {0};
    bool ok = p->terms && p->answers && vocabulary(p->terms, language, &names) &&
        (engine == CETTA_ENGINE_METTA ? metta(p, language, source, size) :
         engine == CETTA_ENGINE_DERIVED && transform(p, language, &names, source, size));
    if (ok) {
        p->nodes = calloc(tc_terms_extent(p->terms), sizeof(*p->nodes));
        p->items = p->terms->item;
        ok = p->nodes != NULL;
    }
    for (size_t i = 0; ok && i < language->count; ++i) {
        const Answer a = {p, language, &names, language->questions+i};
        ok = inspect(&a, p->answers[i], a.question->result, NULL) &&
             (!language->admits || language->admits(p, i));
    }
    free(names.slots);
    if (!ok) cetta_proof_program_close(p);
    return ok;
}

bool cetta_proof_program_open(CettaProofProgram *p, CettaCheckRoute route,
                              CettaProofEngine engine, const CettaProofLanguage *language) {
    if (engine == CETTA_ENGINE_NATIVE) return true;
    switch (route) {
    case CETTA_CHECK_KERNEL_LEAN:
        return engine == CETTA_ENGINE_METTA ?
            cetta_proof_program_read(p, engine, language, lean_metta, lean_metta_len) :
            cetta_proof_program_read(p, engine, language, lean_transform, lean_transform_len);
    case CETTA_CHECK_KERNEL_MM0:
        return engine == CETTA_ENGINE_METTA ?
            cetta_proof_program_read(p, engine, language, mm0_metta, mm0_metta_len) :
            cetta_proof_program_read(p, engine, language, mm0_transform, mm0_transform_len);
    case CETTA_CHECK_KERNEL_HOL:
        return engine == CETTA_ENGINE_METTA ?
            cetta_proof_program_read(p, engine, language, hol_metta, hol_metta_len) :
            cetta_proof_program_read(p, engine, language, hol_transform, hol_transform_len);
    case CETTA_CHECK_KERNEL_MG:
        return engine == CETTA_ENGINE_METTA ?
            cetta_proof_program_read(p, engine, language, mg_metta, mg_metta_len) :
            cetta_proof_program_read(p, engine, language, mg_transform, mg_transform_len);
    default: return false;
    }
}

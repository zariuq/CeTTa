/* Evaluate lean4export declarations against the two authored presentations.
 * The input is an indexed DAG. Retain the indices, binder spellings and
 * previous installations. Each JSON value is borrowed for one line only.
 * A declaration determines its own universe parameter numbering.
 */
#define _POSIX_C_SOURCE 200809L
#include "lean_authored.h"
#include "lean_json.h"
#include "decimal_integer.h"
#include "utf8.h"
#include "native/json_direct_v1.h"
#include "native/tcalc/tcalc_binder.h"
#include "native/tcalc/reference/tcalc_binder_name.h"
#include "native/tcalc/tcalc_derivation.h"
#include "native/tcalc/tcalc_formation.h"
#include "native/tcalc/tcalc_functional.h"
#include "native/tcalc/tcalc_pool.h"
#include "native/tcalc/tcalc_term_memo.h"
#include "native/tcalc/tcalc_syntax.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    TcTerm *data;
    size_t size, cap;
} Terms;

typedef struct { Terms dense; TcTermMemo sparse; } Index;

typedef enum {
    ZERO, PARAM, SUCC, MAXIMUM, IMAX, VAR, SORT, CONST, LAM, PI, APP, LET, LIT_NAT, LIT_STR, LIT_BYTES, PROJ
} Kind;

/* Source references are resolved at the point of definition. In particular
 * a later record cannot justify an earlier forward reference. */
typedef struct {
    Kind kind;
    uint32_t first, count;
    TcTerm label;
    uint64_t number;
    size_t revision;
    TcTerm kernel, logical;
    TcSpelling spelling;
    uint32_t loose;
    bool reserved_aux, has_numeral, has_positive;
} Node;

typedef struct {
    TcTerm name, tag;
    size_t requested;
    bool licensed;
} Operation;

typedef struct {
    TcTerms *terms;
    TcProgram *kernel;
    TcFunctional *plan;
    const char *logic;
    TcProgram *logic_program;
    TcJudgments *judgments;
    Terms facts, hints;
    TcTerm decl_claim, ops;
    Operation operation[7];
    size_t operations;
    size_t pinned, scope;
    TcTermMemo ids;
    TcTripleMemo pairs;
    Index names, levels, exprs;
    Terms keys, edges, params, texts, utf8, lookups;
    Terms history, roots, stack, recursors, rules;
    Node *node;
    size_t nodes, capacity;
    uint64_t fuel, budget, left, work, calls, hits;
    size_t line, checked, derived;
    const LeanVersion *version;
    TcTerm projection;
    Terms permissions, assumptions;
    CettaLeanProfile admission;
    bool editions, meta, quotient, recomputed_metadata, uses_literals;
    uint8_t quot_seen;
    TcTerm quot_records[4], quot_names[5];
    TcTerm out_param, semi_out_param, opt_param, auto_param;
    const char *outcome, *reason;
    FILE *output;
    char *packet;
    size_t packet_size;
} Export;

static bool stop(Export *e, const char *outcome, const char *reason) {
    if (!e->outcome) { e->outcome = outcome; e->reason = reason; }
    return false;
}
static bool fault(Export *e) { return stop(e, "fault", "allocation"); }
static bool malformed(Export *e) { return stop(e, "rejected", "malformed-export"); }
static bool decline(Export *e, const char *why) { return stop(e, "declined", why); }

static bool grow(void **items, size_t *cap, size_t size) {
    size_t n = *cap ? 2 * *cap : 16;
    if (n <= *cap || n > UINT32_MAX || n > SIZE_MAX / size) return false;
    void *p = realloc(*items, n * size);
    if (!p) return false;
    *items = p;
    *cap = n;
    return true;
}

static bool append(Export *e, Terms *xs, TcTerm x) {
    if (xs->size >= xs->cap && !grow((void **)&xs->data, &xs->cap, sizeof(TcTerm))) return fault(e);
    xs->data[xs->size++] = x;
    return true;
}

static TcTerm text(Export *e, const char *word) {
    return tc_string(e->terms, word, strlen(word));
}

static TcTerm symbol(Export *e, const char *word) {
    return tc_symbol(e->terms, word, strlen(word));
}

static TcTerm form(Export *e, const TcTerm *items, size_t length) {
    if (length > UINT32_MAX) { fault(e); return 0; }
    for (size_t i = 0; i < length; ++i) if (!items[i]) { fault(e); return 0; }
    TcTerm x = tc_expression(e->terms, items, (uint32_t)length);
    if (!x) fault(e);
    return x;
}

#define FORM(...) form(e, (TcTerm[]){__VA_ARGS__}, sizeof((TcTerm[]){__VA_ARGS__}) / sizeof(TcTerm))
#define CON(name, ...) FORM(text(e, name), __VA_ARGS__)

static TcTerm flag(Export *e, bool b) { return CON(b ? "bool.t" : "bool.f"); }

static TcTerm count(Export *e, uint64_t n) {
    if (n > e->left) { decline(e, "unary-index-budget"); return 0; }
    e->left -= n;
    TcTerm value = CON("nat.z");
    while (value && n--) value = CON("nat.s", value);
    return value;
}

static TcTerm binary(Export *e, uint64_t n, bool name) {
    if (!n) return CON(name ? "nm.nil" : "num.zero");
    TcTerm x = CON(name ? "nm.nil" : "pos.one");
    uint64_t bit = 1;
    while (bit <= n / 2) bit <<= 1;
    while ((bit >>= 1))
        x = CON(name ? (n & bit ? "nm.i" : "nm.o") : (n & bit ? "pos.bit1" : "pos.bit0"), x);
    return name ? x : CON("num.pos", x);
}

/* The guest uses binary numerals of arbitrary length. Read decimal
 * digits once, while their JSON storage is still available. */
static TcTerm numeral(Export *e, const Atom *input) {
    const char *s = string(input);
    if (!s || !*s || s[strspn(s,"0123456789")]) { malformed(e); return 0; }
    CettaDecInt n;
    uint32_t *words = NULL;
    size_t count = 0;
    cetta_decint_init(&n);
    bool ok = cetta_decint_set_text(&n,s) && cetta_decint_words(&n,&words,&count);
    cetta_decint_free(&n);
    if (!ok) { fault(e); return 0; }
    TcTerm positive = 0;
    while (count) {
        uint32_t word = words[--count];
        for (uint32_t bit = UINT32_C(1) << 31; bit; bit >>= 1) {
            if (positive) positive = CON((word & bit) ? "pos.bit1" : "pos.bit0",positive);
            else if (word & bit) positive = CON("pos.one");
        }
    }
    free(words);
    TcTerm value = positive ? CON("num.pos",positive) : CON("num.zero");
    return value && append(e,&e->roots,value) ? value : 0;
}

static TcTerm byte_sequence(Export *e, const Atom *input, bool hex) {
    if (input->kind != ATOM_GROUNDED || input->ground.gkind != GV_STRING ||
        atom_string_len(input) > UINT32_MAX) { malformed(e); return 0; }
    size_t n = atom_string_len(input);
    if (hex && n % 2) { malformed(e); return 0; }
    const char *s = input->ground.sval;
    TcTerm xs = CON("nums.nil");
    while (n && xs) {
        uint8_t x;
        if (hex) {
            n -= 2;
            if (!lean_json_byte(s+n,&x)) { malformed(e); return 0; }
        } else x = (uint8_t)s[--n];
        xs = CON("nums.cons",binary(e,x,false),xs);
    }
    return xs && append(e,&e->roots,xs) ? xs : 0;
}

/* The literal family observes Unicode scalars, including embedded NUL.
 * The source bytes and their code sequence are interned together. */
static TcTerm literal_text(Export *e, const Atom *input) {
    if (input->kind != ATOM_GROUNDED || input->ground.gkind != GV_STRING ||
        atom_string_len(input) > UINT32_MAX) { malformed(e); return 0; }
    size_t n = atom_string_len(input);
    const char *s = input->ground.sval;
    TcTerm value = FORM(FORM(symbol(e,"Free"),text(e,"Text")),tc_string(e->terms,s,n));
    if (!value) return 0;
    for (size_t i = 0; i < e->texts.size; i += 2)
        if (e->texts.data[i] == value) return value;
    TcTerm codes = CON("nums.nil");
    while (n && codes) {
        size_t pos = n - 1;
        while (pos && ((unsigned char)s[pos] & 0xc0) == 0x80) --pos;
        uint32_t scalar, width;
        if (!cetta_utf8_decode_one((const uint8_t *)s,n,pos,&scalar,&width) || width != n-pos) {
            malformed(e);
            return 0;
        }
        codes = CON("nums.cons",binary(e,scalar,false),codes);
        n = pos;
    }
    if (!codes || !append(e,&e->roots,value) || !append(e,&e->roots,codes) ||
        !append(e,&e->texts,value) || !append(e,&e->texts,codes)) return 0;
    if (e->editions) {
        TcTerm bytes = byte_sequence(e,input,false);
        if (!bytes || !append(e,&e->utf8,bytes)) return 0;
    }
    return value;
}

/* Validate all keys, including duplicates. A new exporter can add
 * semantic fields, so an unfamiliar record cannot be treated as an old one. */
static bool fields(Export *e, Atom *a, const char *names) {
    int valid = lean_json_fields(a, names);
    return valid > 0 || (valid < 0 ? malformed(e) : stop(e,"rejected","unknown-field"));
}

/* Exports usually number every object consecutively. A sparse key can
 * still be introduced and cited before a lower key. No unfilled slot
 * licenses a reference, even while reading its own definition. */
static bool prior(Export *e, Atom *id, const Index *xs, TcTerm *out) {
    uint64_t i;
    if (!natural(id,&i)) return malformed(e);
    if (i < xs->dense.size) {
        *out = xs->dense.data[i];
        return true;
    }
    TcTerm entry = tc_memo_get(&xs->sparse,i);
    if (!entry) return malformed(e);
    *out = entry-1;
    return true;
}

static bool index_at(Export *e, Atom *a, const Index *xs, uint64_t *key) {
    return (natural(a,key) && *key >= xs->dense.size && !tc_memo_get(&xs->sparse,*key)) ||
           malformed(e);
}

static bool publish_index(Export *e, Index *xs, uint64_t key, TcTerm value) {
    if (key == xs->dense.size) return append(e,&xs->dense,value);
    if (value == UINT32_MAX) return fault(e);
    tc_memo_put(&xs->sparse,key,value+1);
    return tc_memo_get(&xs->sparse,key) == value+1 || fault(e);
}

static void free_index(Index *xs) {
    free(xs->dense.data);
    free(xs->sparse.slots);
}

/* Structured names are interned before assigning a kernel code.
 * The candidate can never evade freshness by re-exporting a name. */
static TcTerm name_code(Export *e, TcTerm name) {
    TcTerm code = tc_memo_get(&e->ids,name);
    if (code) return code;
    /* The anonymous name is entered first and receives the empty code.
     * Number names by their first appearance, independent of temporary
     * proof terms and of whether the logical view is requested. */
    code = binary(e,e->ids.used + 1,true);
    if (!code || !append(e,&e->roots,name) || !append(e,&e->roots,code)) return 0;
    tc_memo_put(&e->ids,name,code);
    if (tc_memo_get(&e->ids,name) != code) { fault(e); return 0; }
    return code;
}

static bool name_record(Export *e, Atom *a) {
    Atom *v = field(a, "str");
    bool part = v != NULL;
    if (!part) v = field(a,"num");
    TcTerm parent;
    uint64_t id;
    if (!index_at(e,field(a,"in"), &e->names,&id) || !fields(e, v, part ? "pre str" : "pre i") ||
        !prior(e,field(v,"pre"), &e->names,&parent)) return false;
    TcTerm name;
    if (part) {
        const Atom *s = field(v,"str");
        if (!s || s->kind != ATOM_GROUNDED || s->ground.gkind != GV_STRING) return malformed(e);
        name = CON("lean:str", parent, FORM(FORM(symbol(e,"Free"),text(e,"Text")),
                                            tc_string(e->terms,s->ground.sval,atom_string_len(s))));
    } else {
        char small[24];
        const char *digits = natural_digits(field(v,"i"),small);
        if (!digits) return malformed(e);
        name = CON("lean:num", parent, tc_number(e->terms,digits,strlen(digits)));
    }
    TcTerm code = name ? name_code(e,name) : 0;
    if (!code) return false;
    if (part && parent == e->names.dense.data[0]) {
        Atom *label = field(v,"str");
        if (is(label,"optParam")) e->opt_param = code;
        if (is(label,"autoParam")) e->auto_param = code;
        if (is(label,"outParam")) e->out_param = code;
        if (is(label,"semiOutParam")) e->semi_out_param = code;
    }
    return publish_index(e,&e->names,id,name);
}

static bool edge(Export *e, Atom *id, const Index *indices) {
    TcTerm n;
    return prior(e,id,indices,&n) && append(e,&e->edges,n);
}

/* Lean reserves the leading name component _nested in inductive
 * signatures. Projections carry a resolved structure name as well. */
static bool nested_prefix(Export *e, TcTerm name) {
    TcTerm root = e->names.dense.data[0];
    while (name != root) {
        TcTerm parent = tc_item(e->terms,name,1);
        if (parent == root)
            return tc_item(e->terms,name,0) == text(e,"lean:str") &&
                   tc_item(e->terms,tc_item(e->terms,name,2),1) == text(e,"_nested");
        name = parent;
    }
    return false;
}

static bool save_node(Export *e, Node n, Index *index, uint64_t id) {
    if (e->nodes == e->capacity && !grow((void **)&e->node,&e->capacity,sizeof(Node))) return fault(e);
    n.count = (uint32_t)(e->edges.size - n.first);
    n.reserved_aux = (n.kind == CONST || n.kind == PROJ) && nested_prefix(e,n.label);
    n.has_numeral = n.kind == LIT_NAT;
    n.has_positive = n.has_numeral && n.label != CON("num.zero");
    for (uint32_t i = 0; i < n.count; ++i) {
        Node *child = &e->node[e->edges.data[n.first+i]];
        n.reserved_aux |= child->reserved_aux;
        n.has_numeral |= child->has_numeral;
        n.has_positive |= child->has_positive;
        uint32_t loose = child->loose;
        if (loose && i+1 == n.count && (n.kind == LAM || n.kind == PI || n.kind == LET)) --loose;
        if (n.loose < loose) n.loose = loose;
    }
    e->node[e->nodes] = n;
    return publish_index(e,index,id,(TcTerm)e->nodes++);
}

static bool level_record(Export *e, Atom *a) {
    Node n = {.first = (uint32_t)e->edges.size};
    uint64_t id;
    if (!index_at(e,field(a,"il"), &e->levels,&id)) return false;
    Atom *v;
    if ((v = field(a,"param"))) {
        n.kind = PARAM;
        if (!prior(e,v,&e->names,&n.label)) return false;
    } else if ((v = field(a,"succ"))) {
        n.kind = SUCC;
        if (!edge(e,v,&e->levels)) return false;
    } else {
        n.kind = field(a,"max") ? MAXIMUM : IMAX;
        v = array(field(a,n.kind == MAXIMUM ? "max" : "imax"));
        if (!v) return malformed(e);
        if (v->expr.len != 2 || !edge(e,v->expr.elems[0],&e->levels) ||
            !edge(e,v->expr.elems[1],&e->levels)) return malformed(e);
    }
    return save_node(e,n,&e->levels,id);
}

static bool expression_record(Export *e, Atom *a) {
    Node n = {.first = (uint32_t)e->edges.size};
    uint64_t id;
    if (!index_at(e,field(a,"ie"),&e->exprs,&id)) return false;
    Atom *v;
    if ((v = field(a,"sort"))) {
        n.kind = SORT;
        if (!edge(e,v,&e->levels)) return false;
    } else if ((v = field(a,"bvar"))) {
        n.kind = VAR;
        if (!natural(v,&n.number) || n.number >= UINT32_MAX) return malformed(e);
        n.loose = (uint32_t)n.number+1;
    } else if ((v = field(a,"const"))) {
        n.kind = CONST;
        if (!fields(e,v,"name us") || !prior(e,field(v,"name"),&e->names,&n.label)) return false;
        Atom *us = array(field(v,"us"));
        if (!us) return malformed(e);
        for (size_t i = 0; i < us->expr.len; ++i)
            if (!edge(e,us->expr.elems[i],&e->levels)) return false;
    } else if ((v = field(a,"app"))) {
        n.kind = APP;
        if (!fields(e,v,"fn arg") || !edge(e,field(v,"fn"),&e->exprs) ||
            !edge(e,field(v,"arg"),&e->exprs)) return false;
    } else if (field(a,"lam") || field(a,"forallE") || field(a,"letE")) {
        n.kind = field(a,"lam") ? LAM : field(a,"forallE") ? PI : LET;
        v = field(a,n.kind == LAM ? "lam" : n.kind == PI ? "forallE" : "letE");
        if (!fields(e,v,n.kind == LET ? "type value body name nondep" : "type body name binderInfo") ||
            !prior(e,field(v,"name"),&e->names,&n.label) ||
            !edge(e,field(v,"type"),&e->exprs)) return false;
        if (n.kind == LET) {
            bool nondep;
            if (!boolean(field(v,"nondep"), &nondep) || !edge(e,field(v,"value"),&e->exprs))
                return malformed(e);
        } else {
            Atom *bi = field(v,"binderInfo");
            if (!is(bi,"default") && !is(bi,"implicit") && !is(bi,"strictImplicit") &&
                !is(bi,"instImplicit")) return malformed(e);
        }
        if (!edge(e,field(v,"body"),&e->exprs)) return false;
    } else if ((v = field(a,"proj"))) {
        n.kind = PROJ;
        if (!fields(e,v,"typeName idx struct") || !prior(e,field(v,"typeName"),&e->names,&n.label) ||
            !natural(field(v,"idx"),&n.number) || n.number >= UINT32_MAX ||
            !edge(e,field(v,"struct"),&e->exprs))
            return malformed(e);
    } else if ((v = field(a,"natVal"))) {
        n.kind = LIT_NAT;
        if (!(n.label = numeral(e,v))) return false;
    } else if ((v = field(a,"strVal"))) {
        n.kind = LIT_STR;
        if (!(n.label = literal_text(e,v))) return false;
    } else if ((v = field(a,"byteArrayVal"))) {
        if (!e->editions) return decline(e,"byte-literal");
        n.kind = LIT_BYTES;
        if (!(n.label = byte_sequence(e,v,true))) return false;
    } else return decline(e,"expression-form");
    return save_node(e,n,&e->exprs,id);
}


/* The native spelling includes the final dot. A Lean name which is
 * not an identifier in this grammar keeps its source index and uses a
 * capture-avoiding display name on the Transform side. */
static TcSpelling binder_name(Export *e, TcTerm abstraction, TcTerm name, TcSpelling body_names) {
    TcTerms *t = e->terms;
    TcSpelling children[] = {0,body_names};
    if (tc_length(t,name) == 3 && tc_item(t,name,0) == text(e,"lean:str")) {
        TcTerm part = tc_item(t,name,2);
        size_t len;
        const char *label = tc_bytes(t,tc_item(t,part,1),&len);
        char *head = malloc(len+1);
        if (!head) { fault(e); return 0; }
        memcpy(head,label,len);
        head[len] = '.';
        bool valid = tr_binder_head(head,len+1);
        TcSpelling bound = tc_spell(t,abstraction,valid ? head : "v.",valid ? len+1 : 2,children,2);
        free(head);
        return bound;
    }
    return tc_spell(t,abstraction,"v.",2,children,2);
}

/* Build native abstraction nodes and the corresponding inputs of the
 * algorithmic presentation in the same postorder visit. References in the
 * wire graph stay shared even for repeated and shadowed occurrences. */
static bool translate(Export *e, Node *n) {
    TcTerms *t = e->terms;
    const TcTerm *edges = n->count ? &e->edges.data[n->first] : NULL;
    Node *a = n->count ? &e->node[edges[0]] : NULL;
    Node *b = n->count > 1 ? &e->node[edges[1]] : NULL;
    TcTerm x = a ? a->kernel : 0, y = b ? b->kernel : 0;
    TcTerm u = a ? a->logical : 0, v = b ? b->logical : 0;
    n->logical = 0;
    n->spelling = 0;
    switch (n->kind) {
    case ZERO:
        n->kernel = CON("lv.zero");
        if (e->logic_program) n->logical = CON("lean:zero");
        break;
    case PARAM: {
        size_t k = 0;
        while (k < e->params.size && e->params.data[k] != n->label) ++k;
        if (k == e->params.size) return stop(e,"rejected","unbound-level-parameter");
        n->kernel = CON("lv.param",count(e,k));
        if (e->logic_program) n->logical = CON("lean:param",tc_integer(t,(int64_t)k));
        break;
    }
    case SUCC:
        n->kernel = CON("lv.succ",x);
        if (u) n->logical = CON("lean:succ",u);
        break;
    case MAXIMUM: case IMAX:
        n->kernel = CON(n->kind == MAXIMUM ? "lv.max" : "lv.imax",x,y);
        if (u && v) n->logical = CON(n->kind == MAXIMUM ? "lean:max" : "lean:imax",u,v);
        break;
    case VAR: {
        if (e->logic_program) {
            TcTerm index = tc_integer(t,(int64_t)n->number);
            n->logical = tc_binding_form(t,TC_BINDER_INDEX,&index,1);
        }
        n->kernel = CON("e.bvar",count(e,n->number));
        break;
    }
    case SORT:
        n->kernel = CON("e.sort",x);
        if (u) n->logical = CON("lean:sort",u);
        break;
    case CONST: {
        TcTerm list = CON("lvs.nil");
        Terms vector = {0};
        if (e->logic_program && !append(e,&vector,FORM(symbol(e,"Vec"),text(e,"Level")))) return false;
        for (size_t i = 0; i < n->count; i++) {
            list = CON("lvs.cons",e->node[edges[n->count-i-1]].kernel,list);
            if (e->logic_program && !append(e,&vector,e->node[edges[i]].logical)) {
                free(vector.data);
                return false;
            }
        }
        TcTerm key = name_code(e,n->label);
        if (!append(e,&e->lookups,key)) { free(vector.data); return false; }
        n->kernel = CON("e.const",key,list);
        if (e->logic_program) n->logical = CON("lean:const",n->label,form(e,vector.data,vector.size));
        free(vector.data);
        break;
    }
    case APP:
        /* Ask for a shortcut only at a saturated use. Each operand
         * can wrap its numeral, as in an overloaded numeral instance.
         * A literal in an unrelated branch cannot request a proof. */
        /* When both operands contain only zero literals, try ordinary
         * computation without preparing an arithmetic family. */
        if (a->kind == APP && b->has_numeral &&
            (b->has_positive || e->node[e->edges.data[a->first+1]].has_positive) &&
            e->node[e->edges.data[a->first+1]].has_numeral) {
            Node *fn = &e->node[e->edges.data[a->first]];
            if (fn->kind == CONST && !fn->count) {
                TcTerm key = tc_item(t,fn->kernel,1);
                for (size_t i = 0; i < e->operations; ++i)
                    if (e->operation[i].name == key) e->operation[i].requested = e->scope;
            }
        }
        n->kernel = CON("e.app",x,y);
        if (u && v) {
            n->logical = CON("lean:app",u,v);
            TcSpelling kids[] = {0,a->spelling,b->spelling};
            n->spelling = tc_spell(t,n->logical,NULL,0,kids,3);
        }
        break;
    case PI: case LAM: case LET: {
        Node *body_node = &e->node[edges[n->count-1]];
        n->kernel = n->kind == LET ? CON("e.let",x,y,body_node->kernel) :
                    CON(n->kind == PI ? "e.pi" : "e.lam",x,y);
        if (u && v && body_node->logical) {
            TcTerm abstraction = tc_binding_form(t,TC_BINDER_LAMBDA,&body_node->logical,1);
            n->logical = n->kind == LET ? CON("lean:let",v,u,abstraction) :
                CON(n->kind == PI ? "lean:pi" : "lean:lam",u,abstraction);
            TcSpelling bound = binder_name(e,abstraction,n->label,body_node->spelling);
            TcSpelling kids[] = {0,b->spelling,a->spelling,bound};
            n->spelling = tc_spell(t,n->logical,NULL,0,n->kind == LET ? kids :
                                   (TcSpelling[]){0,a->spelling,bound},n->kind == LET ? 4 : 3);
        }
        break;
    }
    case LIT_NAT:
        e->uses_literals = true;
        n->kernel = CON("e.nat",n->label);
        break;
    case LIT_STR:
        e->uses_literals = true;
        n->kernel = CON("e.str",n->label);
        break;
    case LIT_BYTES:
        e->uses_literals = true;
        n->kernel = CON("e.bytes",n->label);
        break;
    case PROJ:
        if (!append(e,&e->lookups,name_code(e,n->label))) return false;
        n->kernel = CON("e.proj",name_code(e,n->label),count(e,n->number),x);
        break;
    }
    n->revision = e->scope;
    return n->kernel && !e->outcome;
}

static Node *expression(Export *e, Atom *ref) {
    TcTerm id;
    if (!prior(e,ref,&e->exprs,&id)) return NULL;
    if (e->node[id].loose) { stop(e,"rejected","loose-variable"); return NULL; }
    if (!append(e,&e->stack,id)) return NULL;
    while (e->stack.size) {
        if (!e->left) { decline(e,"translation-budget"); return NULL; }
        --e->left;
        Node *n = &e->node[e->stack.data[e->stack.size-1]];
        if (n->revision == e->scope) { --e->stack.size; continue; }
        size_t top = e->stack.size;
        for (uint32_t j = 0; j < n->count; ++j) {
            TcTerm next = e->edges.data[n->first + j];
            if (e->node[next].revision != e->scope && !append(e,&e->stack,next)) return NULL;
        }
        if (top == e->stack.size) {
            if (!translate(e,n)) return NULL;
            --e->stack.size;
        }
    }
    return &e->node[id];
}

static bool builtins(Export *e) {
    static const char *const keys[][3] = {
        {"kn.quot","Quot"}, {"kn.quotMk","Quot.mk"}, {"kn.quotLift","Quot.lift"},
        {"kn.quotInd","Quot.ind"}, {"kn.eq","Eq"}, {"kn.nat","Nat"},
        {"kn.natZero","Nat.zero"}, {"kn.natSucc","Nat.succ"}, {"kn.bool","Bool"},
        {"kn.boolTrue","Bool.true"}, {"kn.boolFalse","Bool.false"},
        {"kn.natAdd","Nat.add","op.add"}, {"kn.natSub","Nat.sub","op.sub"},
        {"kn.natMul","Nat.mul","op.mul"}, {"kn.natPow","Nat.pow","op.pow"},
        {"kn.natShiftLeft","Nat.shiftLeft","op.shiftLeft"},
        {"kn.natBeq","Nat.beq","op.beq"}, {"kn.natBle","Nat.ble","op.ble"},
        {"kn.string","String"}, {"kn.stringOfList","String.ofList"},
        {"kn.char","Char"}, {"kn.charOfNat","Char.ofNat"},
        {"kn.list","List"}, {"kn.listNil","List.nil"}, {"kn.listCons","List.cons"},
        {"kn.natPred","Nat.pred"},
        {"kn.iff","Iff"}, {"kn.iffIntro","Iff.intro"},
        {"kn.nonempty","Nonempty"}, {"kn.nonemptyIntro","Nonempty.intro"},
        {"kn.propext","propext"}, {"kn.choice","Classical.choice"}, {"kn.quotSound","Quot.sound"},
        {"kn.bytes","ByteArray"}, {"kn.byte","UInt8"}, {"kn.ofNat","UInt8.ofNat"},
        {"kn.arrayMk","Array.mk"}
    };
    ProgramView program = tc_program_view(e->kernel);
    e->editions = tc_constructor(&program,text(e,"rev.declared")) != NULL;
    bool literals = tc_constructor(&program,text(e,"op.admit")) &&
                    tc_constructor(&program,text(e,"kn.natPred"));
    e->ops = CON("ops.nil");
    TcTerm anonymous = CON("lean:anonymous");
    if (!publish_index(e,&e->names,0,anonymous) || !name_code(e,anonymous)) return false;
    if (!save_node(e,(Node){.kind=ZERO},&e->levels,0)) return false;
    TcTerm sorts = FORM(symbol(e,"sorts"),text(e,"LeanKey"),CON("Opt",CON("Name")));
    if (!append(e,&e->keys,symbol(e,"relation-table")) ||
        !append(e,&e->keys,text(e,"lean-name")) || !append(e,&e->keys,sorts)) return false;
    for (size_t i = 0; i < sizeof(keys)/sizeof(*keys); ++i) {
        if (!literals && !strcmp(keys[i][0],"kn.natPred")) continue;
        if (!tc_constructor(&program,text(e,keys[i][0]))) continue;
        const char *p = keys[i][1];
        TcTerm name = anonymous;
        while (*p) {
            size_t len = strcspn(p,".");
            name = CON("lean:str",name,FORM(FORM(symbol(e,"Free"),text(e,"Text")),tc_string(e->terms,p,len)));
            p += len;
            if (*p) ++p;
        }
        TcTerm encoded = name_code(e,name);
        if (i < 5) e->quot_names[i] = encoded;
        if (literals && keys[i][2]) {
            if (e->operations == sizeof(e->operation)/sizeof(*e->operation))
                return stop(e,"fault","literal-operations");
            e->operation[e->operations++] = (Operation){.name=encoded, .tag=CON(keys[i][2])};
        }
        TcTerm pair = FORM(symbol(e,"tuple"),CON(keys[i][0]),CON("opt.some",CON("Name"),encoded));
        if (!append(e,&e->keys,pair)) return false;
    }
    return !e->outcome;
}

typedef struct {
    TcTerm values[11];
    size_t count;
} World;

static bool table(Export *e, Terms *xs, const char *family, TcTerm sorts) {
    xs->size = 0;
    return append(e,xs,symbol(e,"relation-table")) &&
           append(e,xs,text(e,family)) && append(e,xs,sorts);
}

static TcTerm checked(Export *e, const World *world, TcTerm sort, TcTerm subject);

static bool snapshot(Export *e, const Terms *candidates, World *world) {
    Terms rows = {0};
    TcTermMemo present = {0}, equations = {0};
    TcTerm sorts = symbol(e,"sorts"), tuple = symbol(e,"tuple");
    TcTerm name = text(e,"Name"), ci = CON("ConstInfo");
    TcTerm signature = FORM(sorts,name,CON("Opt",ci));
    if (!table(e,&rows,"env-const",signature)) goto done;
    for (size_t i = 0; i < e->history.size; ++i) {
        TcTerm info = e->history.data[i], key = tc_item(e->terms,info,1);
        if (!tc_memo_put(&present,key,key)) { fault(e); goto done; }
        if (!append(e,&rows,FORM(tuple,key,CON("opt.some",ci,info)))) goto done;
    }
    for (size_t i = 0; i < candidates->size; ++i) {
        TcTerm key = candidates->data[i];
        if (tc_memo_get(&present,key)) { stop(e,"rejected","duplicate-declaration"); goto done; }
        if (!tc_memo_put(&present,key,key)) { fault(e); goto done; }
        if (!append(e,&rows,FORM(tuple,key,CON("opt.none",ci)))) goto done;
    }
    /* A negative observation is different from an unavailable relation.
     * Include the names used by this declaration and the equality lookup
     * used to check the prerequisites of the standard axioms. */
    size_t keys = e->uses_literals ? e->keys.size - 3 : 0;
    for (size_t i = 0; i <= e->lookups.size + keys; ++i) {
        TcTerm key;
        if (!i) key = e->quot_names[4];
        else if (i <= e->lookups.size) key = e->lookups.data[i-1];
        else {
            TcTerm tuple_row = e->keys.data[i-e->lookups.size+2];
            key = tc_item(e->terms,tc_item(e->terms,tuple_row,2),2);
        }
        if (!key || tc_memo_get(&present,key)) continue;
        if (!tc_memo_put(&present,key,key)) { fault(e); goto done; }
        if (!append(e,&rows,FORM(tuple,key,CON("opt.none",ci)))) goto done;
    }
    world->values[0] = form(e,rows.data,rows.size);
    world->values[1] = form(e,e->keys.data,e->keys.size);
    world->values[2] = FORM(symbol(e,"relation-table"),text(e,"quot-init"),
                            FORM(sorts,text(e,"Bool")),FORM(tuple,flag(e,e->quotient)));
    if (!table(e,&rows,"eqns-for",FORM(sorts,name,text(e,"Eqns")))) goto done;
    for (size_t j = e->rules.size; j; j -= 2) {
        TcTerm key = e->rules.data[j-2], tail = tc_memo_get(&equations,key);
        TcTerm eqs = CON("eqns.cons",e->rules.data[j-1],tail ? tail : CON("eqns.nil"));
        if (!tc_memo_put(&equations,key,eqs)) { fault(e); goto done; }
    }
    for (size_t i = 0; i < e->history.size; ++i) {
        TcTerm key = tc_item(e->terms,e->history.data[i],1);
        TcTerm eqs = tc_memo_get(&equations,key);
        if (!eqs) eqs = CON("eqns.nil");
        if (!append(e,&rows,FORM(tuple,key,eqs))) goto done;
    }
    /* A type former under consideration can already occur in a field.
     * Its prior equation list is empty by freshness. */
    for (size_t i = 0; i < candidates->size; ++i)
        if (!append(e,&rows,FORM(tuple,candidates->data[i],CON("eqns.nil")))) goto done;
    world->values[3] = form(e,rows.data,rows.size);
    if (!table(e,&rows,"rec-name",FORM(sorts,name,text(e,"Nat"),name))) goto done;
    for (size_t i = 0; i < e->recursors.size; ++i)
        if (!append(e,&rows,e->recursors.data[i])) goto done;
    world->values[4] = form(e,rows.data,rows.size);
    world->count = 5;
    if (e->editions) {
        world->values[world->count++] = FORM(symbol(e,"relation-table"),text(e,"declared-features"),
            FORM(sorts,text(e,"Bool")),FORM(tuple,flag(e,e->version->declares_features)));
        world->values[world->count++] = FORM(symbol(e,"relation-table"),text(e,"early-release"),
            FORM(sorts,text(e,"Bool")),FORM(tuple,flag(e,e->version == lean_version("3.1.0"))));
        if (!table(e,&rows,"family-features",FORM(sorts,name,text(e,"Features")))) goto done;
        for (size_t i = 0; i < e->permissions.size; ++i)
            if (!append(e,&rows,e->permissions.data[i])) goto done;
        world->values[world->count++] = form(e,rows.data,rows.size);
    }
    if (e->texts.size) {
        TcTerm txt = text(e,"Text");
        if (!table(e,&rows,"text-codes",FORM(sorts,txt,text(e,"Nums")))) goto done;
        for (size_t i = 0; i < e->texts.size; i += 2)
            if (!append(e,&rows,FORM(tuple,e->texts.data[i],e->texts.data[i+1]))) goto done;
        world->values[world->count++] = form(e,rows.data,rows.size);
        if (e->editions && e->version->has_byte_arrays) {
            if (!table(e,&rows,"text-utf8",FORM(sorts,txt,text(e,"Nums")))) goto done;
            for (size_t i = 0; i < e->utf8.size; ++i)
                if (!append(e,&rows,FORM(tuple,e->texts.data[2*i],e->utf8.data[i]))) goto done;
            world->values[world->count++] = form(e,rows.data,rows.size);
        }
        if (!table(e,&rows,"text-eq",FORM(sorts,txt,txt,text(e,"Bool")))) goto done;
        for (size_t i = 0; i < e->texts.size; i += 2)
            for (size_t j = 0; j < e->texts.size; j += 2)
                if (!append(e,&rows,FORM(tuple,e->texts.data[i],e->texts.data[j],flag(e,i == j)))) goto done;
        world->values[world->count++] = form(e,rows.data,rows.size);
    }
    if (!e->projection) {
        e->projection = e->editions ? checked(e,world,text(e,"ProjPolicy"),CON("rev.policy"))
                                    : CON("pg.strictNeverZero");
        if (!e->projection || !append(e,&e->roots,e->projection)) goto done;
    }
done:
    free(present.slots);
    free(equations.slots);
    free(rows.data);
    return !e->outcome;
}

static TcCheckedCall call(Export *e, const World *world, TcTerm sort, TcTerm subject,
                          uint64_t allowance) {
    TcInterpretation how = {.step=TC_STEP_ONE,.budget=allowance};
    uint64_t remaining = allowance;
    TcCheckedCall answer = tc_functional_call(e->plan,&how,world->values,
        world->count,sort,subject,&remaining);
    e->calls += answer.calls;
    e->hits += answer.hits;
    e->work += allowance - remaining;
    e->left -= allowance - remaining;
    return answer;
}

static TcTerm checked(Export *e, const World *world, TcTerm sort, TcTerm subject) {
    if (e->outcome) return 0;
    TcCheckedCall answer = call(e,world,sort,subject,e->left);
    switch (answer.status) {
    case TC_CALL_CHECKED:
        if (tc_item(e->terms,subject,0) == text(e,"decl.check") ||
            tc_item(e->terms,subject,0) == text(e,"judge.safe")) e->decl_claim = answer.claim;
        return answer.value;
    case TC_CALL_UNFINISHED: decline(e,"work-budget"); break;
    case TC_CALL_UNRESOLVED: decline(e,"unresolved-premise"); break;
    case TC_CALL_AMBIGUOUS: decline(e,"ambiguous-answer"); break;
    case TC_CALL_FAILED: stop(e,"fault","kernel-replay"); break;
    }
    return 0;
}

/* Propose typed cuts for judge.safe. Neither a matching shape nor a
 * type inferred here can authorize a step. */
static bool head(Export *e, TcTerm x, const char *name, uint32_t arity);

/* Only res.no leaves a caller free to choose an alternative or to
 * report failure of a required premise. Preserve any earlier stop. */
static TcTerm checked_result(Export *e, const World *world, TcTerm type, TcTerm request) {
    TcTerm res = checked(e,world,CON("Res",type),request);
    if (res && head(e,res,"res.ok",2)) return tc_item(e->terms,res,2);
    if (res && head(e,res,"res.no",1)) return 0;
    if (res && head(e,res,"res.out",1)) decline(e,"kernel-fuel");
    else stop(e,"fault","unexpected-answer");
    return 0;
}

static TcTerm answer_expr(Export *e, const World *world, TcTerm kx, TcTerm task) {
    return checked_result(e,world,CON("Expr"),CON("chk.run",kx,binary(e,e->fuel,false),task));
}

static TcTerm sort_at(Export *e, const World *world, TcTerm kx, TcTerm ctx, TcTerm type) {
    return checked_result(e,world,CON("Level"),CON("chk.sortOf",kx,binary(e,e->fuel,false),ctx,type));
}

static TcTerm application_at(Export *e, const World *world, TcTerm kx, TcTerm ctx,
                             TcTerm pi, TcTerm x, TcTerm domain, TcTerm fn, TcTerm arg) {
    TcTerm a = tc_item(e->terms,pi,1), b = tc_item(e->terms,pi,2);
    TcTerm target = checked(e,world,text(e,"Expr"),CON("e.inst",b,x,CON("nat.z")));
    if (!target) return 0;
    TcTerm proof = CON("ev.app",a,b,fn,arg);
    if (target == domain) return proof;
    TcTerm l = sort_at(e,world,kx,ctx,domain);
    return l ? CON("ev.cast",target,l,CON("ev.check",binary(e,e->fuel,false)),proof) : 0;
}

/* A stuck proof argument may be compared with a constructor application
 * at the indices already present in its type. No opaque body is opened.
 * The ordinary checker must verify both the new argument and the step
 * out of the intermediate application. */
static TcTerm proof_argument(Export *e, const World *world, TcTerm kx, TcTerm ctx,
                             TcTerm x, TcTerm y, TcTerm domain) {
    TcTerms *t = e->terms;
    if (!head(e,x,"e.app",2)) return 0;
    TcTerm fn = tc_item(t,x,1), arg = tc_item(t,x,2);
    if (head(e,arg,"e.nat",1) || head(e,arg,"e.str",1) || head(e,arg,"e.bytes",1)) return 0;
    TcTerm pi = answer_expr(e,world,kx,CON("task.synth",ctx,fn,fn));
    if (!pi || !head(e,pi,"e.pi",2)) return 0;
    TcTerm a = tc_item(t,pi,1), type = a, args = CON("es.nil");
    while (head(e,type,"e.app",2)) {
        args = CON("es.cons",tc_item(t,type,2),args);
        type = tc_item(t,type,1);
    }
    if (!head(e,type,"e.const",2) || sort_at(e,world,kx,ctx,a) != CON("lv.zero")) return 0;
    TcTerm rec = checked(e,world,CON("Opt",CON("StructRec")),
                         CON("chk.structRec",CON("env.host"),tc_item(t,type,1)));
    if (!rec || !head(e,rec,"opt.some",2)) return 0;
    TcTerm desc = tc_item(t,rec,2);
    if (!head(e,desc,"sr.mk",11)) return 0;
    TcTerm ctor = CON("e.const",tc_item(t,desc,5),tc_item(t,type,2));
    TcTerm candidate = checked(e,world,text(e,"Expr"),CON("e.appN",ctor,args));
    if (!candidate || candidate == arg) return 0;
    TcTerm f = binary(e,e->fuel,false), leaf = CON("ev.check",f);
    TcTerm mid = CON("e.app",fn,candidate);
    if (!checked_result(e,world,CON("Unit"),CON("chk.checkRes",kx,f,ctx,arg,candidate,a)) ||
        !checked_result(e,world,CON("Unit"),CON("chk.checkRes",kx,f,ctx,mid,y,domain))) return 0;
    TcTerm p = application_at(e,world,kx,ctx,pi,arg,domain,leaf,leaf);
    return p ? CON("ev.trans",mid,p,leaf) : 0;
}

static TcTerm application_head(Export *e, TcTerm expr) {
    while (head(e,expr,"e.app",2)) expr = tc_item(e->terms,expr,1);
    return expr;
}

/* A quotient elimination can expose another eliminator with a proof
 * argument. Keep every intermediate expression and replay each step at
 * its own type. Only a declared major pattern suggests this alternative. */
static TcTerm through_eliminator(Export *e, const World *world, TcTerm kx, TcTerm ctx,
                                 TcTerm x, TcTerm y, TcTerm domain, unsigned depth) {
    TcTerm fuel = binary(e,e->fuel,false), leaf = CON("ev.check",fuel);
    Terms path = {0};
    TcTerm proof = 0;
    while (depth-- && head(e,x,"e.app",2)) {
        TcTerm pattern = checked(e,world,CON("Opt",CON("Expr")),CON("chk.majorPat",CON("eqns.host"),x));
        if (!pattern || !head(e,pattern,"opt.some",2)) break;
        TcTerm step = checked_result(e,world,CON("Pair",CON("Expr"),CON("Expr")),
                                     CON("chk.stepJ",kx,fuel,ctx,flag(e,true),flag(e,false),x));
        if (!step || !head(e,step,"pr.mk",4)) break;
        TcTerm next = tc_item(e->terms,step,3), type = tc_item(e->terms,step,4);
        if (next == x) break;
        TcTerm edge = CON("ev.step",fuel,flag(e,true),flag(e,false));
        if (type != domain) {
            TcTerm level = sort_at(e,world,kx,ctx,domain);
            if (!level) break;
            edge = CON("ev.cast",type,level,leaf,edge);
        }
        if (!append(e,&path,next) || !append(e,&path,edge)) break;
        x = next;
        proof = proof_argument(e,world,kx,ctx,x,y,domain);
        if (proof) break;
    }
    if (proof) for (size_t j = path.size; j; j -= 2)
        proof = CON("ev.trans",path.data[j-2],path.data[j-1],proof);
    free(path.data);
    return proof;
}

static TcTerm check_at(Export *e, const World *world, TcTerm kx, TcTerm ctx,
                       TcTerm value, TcTerm type, unsigned depth);

static TcTerm comparison(Export *e, const World *world, TcTerm kx, TcTerm ctx,
                         TcTerm x, TcTerm y, TcTerm domain, unsigned depth) {
    TcTerms *t = e->terms;
    TcTerm fuel = binary(e,e->fuel,false), leaf = CON("ev.check",fuel);
    if (x == y || checked_result(e,world,CON("Unit"),CON("chk.checkRes",kx,fuel,ctx,x,y,domain)))
        return leaf;
    if (e->outcome) return 0;
    if (!depth) { decline(e,"conversion-depth"); return 0; }
    if (head(e,x,"e.pi",2) && head(e,y,"e.pi",2) && head(e,domain,"e.sort",1)) {
        TcTerm a = tc_item(t,x,1), b = tc_item(t,x,2);
        TcTerm inner = CON("lds.cons",CON("ld.c",a),ctx);
        TcTerm u = sort_at(e,world,kx,ctx,a), v = sort_at(e,world,kx,inner,b);
        if (!u || !v) return 0;
        TcTerm p = comparison(e,world,kx,ctx,a,tc_item(t,y,1),CON("e.sort",u),depth-1);
        TcTerm q = p ? comparison(e,world,kx,inner,b,tc_item(t,y,2),CON("e.sort",v),depth-1) : 0;
        if (!q) return 0;
        TcTerm proof = CON("ev.pi",u,v,p,q), inferred = CON("e.sort",CON("lv.imax",u,v));
        if (inferred == domain) return proof;
        TcTerm level = sort_at(e,world,kx,ctx,domain);
        return level ? CON("ev.cast",inferred,level,leaf,proof) : 0;
    }
    /* Application congruence, including differences before the last
     * argument. Dependent instantiation is checked by the Application rule. */
    bool shared_head = head(e,x,"e.app",2) && head(e,y,"e.app",2) &&
                       application_head(e,x) == application_head(e,y);
    if (shared_head) {
        TcTerm f = tc_item(t,x,1), g = tc_item(t,y,1);
        TcTerm pi = answer_expr(e,world,kx,CON("task.synth",ctx,f,f));
        if (pi && head(e,pi,"e.pi",2)) {
            TcTerm a = tc_item(t,pi,1);
            TcTerm p = comparison(e,world,kx,ctx,f,g,pi,depth-1);
            TcTerm q = p ? comparison(e,world,kx,ctx,tc_item(t,x,2),tc_item(t,y,2),a,depth-1) : 0;
            if (q) return application_at(e,world,kx,ctx,pi,tc_item(t,x,2),domain,p,q);
        }
    }
    TcTerm forward = proof_argument(e,world,kx,ctx,x,y,domain);
    if (forward) return forward;
    TcTerm reverse = proof_argument(e,world,kx,ctx,y,x,domain);
    if (reverse) return CON("ev.symm",reverse);
    if (!shared_head) {
        forward = through_eliminator(e,world,kx,ctx,x,y,domain,depth);
        if (forward) return forward;
        reverse = through_eliminator(e,world,kx,ctx,y,x,domain,depth);
        if (reverse) return CON("ev.symm",reverse);
    }
    TcTerm type = answer_expr(e,world,kx,CON("task.whnfTy",ctx,domain));
    if (!type) return 0;
    if (head(e,type,"e.pi",2) && e->editions) {
        /* Congruence on (f z, g z) would immediately ask the same
         * question about f and g under a fresh binder. */
        if (shared_head) return 0;
        TcTerm a = tc_item(t,type,1), b = tc_item(t,type,2);
        TcTerm level = sort_at(e,world,kx,ctx,a);
        TcTerm u = checked(e,world,text(e,"Expr"),CON("e.lift",x));
        TcTerm v = checked(e,world,text(e,"Expr"),CON("e.lift",y));
        if (!level || !u || !v) return 0;
        TcTerm z = CON("e.bvar",CON("nat.z"));
        TcTerm p = comparison(e,world,kx,CON("lds.cons",CON("ld.c",a),ctx),
                              CON("e.app",u,z),CON("e.app",v,z),b,depth-1);
        if (!p) return 0;
        TcTerm q = checked_result(e,world,CON("Unit"),CON("chk.checkRes",kx,fuel,ctx,y,y,type))
                   ? leaf : check_at(e,world,kx,ctx,y,type,depth-1);
        if (!q) return 0;
        TcTerm proof = CON("ev.pointwise",fuel,level,q,p);
        if (type == domain) return proof;
        TcTerm l = sort_at(e,world,kx,ctx,domain);
        return l ? CON("ev.cast",type,l,leaf,proof) : 0;
    }
    TcTerm normal = type;
    TcTerm args = CON("es.nil"), arity = CON("nat.z");
    while (head(e,type,"e.app",2)) {
        args = CON("es.cons",tc_item(t,type,2),args);
        arity = CON("nat.s",arity);
        type = tc_item(t,type,1);
    }
    if (!head(e,type,"e.const",2)) return 0;
    TcTerm rec = checked(e,world,CON("Opt",CON("StructRec")),
                         CON("chk.structRec",CON("env.host"),tc_item(t,type,1)));
    if (!rec || !head(e,rec,"opt.some",2)) return 0;
    TcTerm desc = tc_item(t,rec,2);
    if (!head(e,desc,"sr.mk",11) || tc_item(t,desc,2) != arity ||
        tc_item(t,desc,3) != CON("nat.z") || tc_item(t,desc,4) != flag(e,false)) return 0;
    TcTerm tn = tc_item(t,type,1), cn = tc_item(t,desc,5), ls = tc_item(t,type,2);
    TcTerm n = tc_item(t,desc,7);
    /* Two projections at a closed record type can share the comparison
     * of two fresh variables. Context, type and kernel setting all matter.
     * Only the proposal is shared. Each use rechecks both actual operands. */
    if (e->version->declares_features && domain == type && head(e,x,"e.proj",3) &&
        head(e,y,"e.proj",3) && head(e,n,"nat.s",1) && head(e,tc_item(t,n,1),"nat.s",1)) {
        TcTerm p = tc_triple_get(&e->pairs,kx,ctx,domain);
        if (!p) {
            TcTerm local = CON("ld.c",domain);
            TcTerm fresh = CON("lds.cons",local,CON("lds.cons",local,ctx));
            TcTerm zero = CON("nat.z");
            p = comparison(e,world,kx,fresh,CON("e.bvar",CON("nat.s",zero)),
                           CON("e.bvar",zero),domain,depth-1);
            if (p && !tc_triple_put(&e->pairs,kx,ctx,domain,p)) { fault(e); return 0; }
        }
        if (p) return CON("ev.unique",fuel,p);
    }
    TcTerm top = application_head(e,x);
    if (head(e,top,"e.const",2) && tc_item(t,top,1) == cn && application_head(e,y) == top) return 0;
    TcTerm a = checked(e,world,text(e,"Expr"),CON("e.etaExpand",tn,cn,ls,args,n,x));
    TcTerm b = checked(e,world,text(e,"Expr"),CON("e.etaExpand",tn,cn,ls,args,n,y));
    if (!a || !b || a == x || b == y) return 0;
    if (!checked_result(e,world,CON("Unit"),CON("chk.checkRes",kx,fuel,ctx,x,a,domain))) return 0;
    TcTerm right = leaf;
    if (!checked_result(e,world,CON("Unit"),CON("chk.checkRes",kx,fuel,ctx,y,b,domain))) {
        /* In a dependent telescope the right field can refer to an
         * earlier projection of y. Expand at that actual type, then
         * transport across the checked equality of the field types. */
        TcTerm other = answer_expr(e,world,kx,CON("task.synth",ctx,y,y));
        if (!other || other == domain) return 0;
        TcTerm spine = answer_expr(e,world,kx,CON("task.whnfTy",ctx,other));
        TcTerm params = CON("es.nil");
        while (spine && head(e,spine,"e.app",2)) {
            params = CON("es.cons",tc_item(t,spine,2),params);
            spine = tc_item(t,spine,1);
        }
        if (spine != type || params == args) return 0;
        b = checked(e,world,text(e,"Expr"),CON("e.etaExpand",tn,cn,ls,params,n,y));
        if (!b || !checked_result(e,world,CON("Unit"),CON("chk.checkRes",kx,fuel,ctx,y,b,other))) return 0;
        TcTerm level = sort_at(e,world,kx,ctx,domain);
        if (!level) return 0;
        TcTerm change = comparison(e,world,kx,ctx,other,domain,CON("e.sort",level),depth-1);
        if (!change) return 0;
        right = CON("ev.cast",other,level,change,leaf);
    }
    if (a == b) return CON("ev.trans",a,leaf,CON("ev.symm",right));
    TcTerm fields = comparison(e,world,kx,ctx,a,b,normal,depth-1);
    if (!fields) return 0;
    if (normal != domain) {
        TcTerm l = sort_at(e,world,kx,ctx,domain);
        if (!l) return 0;
        fields = CON("ev.cast",normal,l,leaf,fields);
    }
    return CON("ev.trans",a,leaf,CON("ev.trans",b,fields,CON("ev.symm",right)));
}

/* A conversion can be needed inside the proof term itself, for example
 * in a minor premise of an eliminator. Keep the actual argument at
 * every substitution and cast only its type. */
static TcTerm synthesize(Export *e, const World *world, TcTerm kx, TcTerm ctx,
                         TcTerm value, unsigned depth, TcTerm *type) {
    TcTerms *t = e->terms;
    *type = answer_expr(e,world,kx,CON("task.synth",ctx,value,value));
    if (*type) return CON("ev.check",binary(e,e->fuel,false));
    if (e->outcome || !head(e,value,"e.app",2)) return 0;
    if (!depth) { decline(e,"conversion-depth"); return 0; }
    TcTerm fn = tc_item(t,value,1), arg = tc_item(t,value,2), pi;
    TcTerm p = synthesize(e,world,kx,ctx,fn,depth-1,&pi);
    if (!p || !head(e,pi,"e.pi",2)) return 0;
    TcTerm a = tc_item(t,pi,1), b = tc_item(t,pi,2);
    TcTerm q = check_at(e,world,kx,ctx,arg,a,depth-1);
    if (!q) return 0;
    *type = checked(e,world,text(e,"Expr"),CON("e.inst",b,arg,CON("nat.z")));
    return *type ? CON("ev.app",a,b,p,q) : 0;
}

static TcTerm check_at(Export *e, const World *world, TcTerm kx, TcTerm ctx,
                       TcTerm value, TcTerm type, unsigned depth) {
    TcTerms *t = e->terms;
    if (depth && head(e,type,"e.let",3) && head(e,value,"e.let",3) &&
        tc_item(t,type,1) == tc_item(t,value,1) && tc_item(t,type,2) == tc_item(t,value,2)) {
        TcTerm a = tc_item(t,value,1), x = tc_item(t,value,2), b = tc_item(t,type,3);
        TcTerm u = sort_at(e,world,kx,ctx,a), l = sort_at(e,world,kx,ctx,type);
        TcTerm body = check_at(e,world,kx,CON("lds.cons",CON("ld.l",a,x),ctx),
                               tc_item(t,value,3),b,depth-1);
        if (!u || !l || !body) return 0;
        TcTerm ty = checked(e,world,text(e,"Expr"),CON("e.inst",b,x,CON("nat.z")));
        TcTerm leaf = CON("ev.check",binary(e,e->fuel,false));
        return ty ? CON("ev.cast",ty,l,leaf,CON("ev.let",u,b,leaf,leaf,body)) : 0;
    }
    if (depth && head(e,type,"e.pi",2) && head(e,value,"e.lam",2) &&
        tc_item(t,type,1) == tc_item(t,value,1)) {
        TcTerm a = tc_item(t,value,1), level = sort_at(e,world,kx,ctx,a);
        TcTerm body = check_at(e,world,kx,CON("lds.cons",CON("ld.c",a),ctx),
                               tc_item(t,value,2),tc_item(t,type,2),depth-1);
        return level && body ? CON("ev.lam",level,CON("ev.check",binary(e,e->fuel,false)),body) : 0;
    }
    TcTerm inferred;
    TcTerm proof = synthesize(e,world,kx,ctx,value,depth,&inferred);
    if (!proof || type == inferred) return proof;
    TcTerm sort = sort_at(e,world,kx,ctx,type);
    if (!sort) return 0;
    TcTerm universe = CON("e.sort",sort);
    TcTerm congr = comparison(e,world,kx,ctx,inferred,type,universe,depth);
    if (!congr && !e->outcome && depth) {
        TcTerm a = answer_expr(e,world,kx,CON("task.whnfTy",ctx,inferred));
        TcTerm b = answer_expr(e,world,kx,CON("task.whnfTy",ctx,type));
        if (!a || !b || (a == inferred && b == type)) return 0;
        congr = comparison(e,world,kx,ctx,a,b,universe,depth-1);
        if (!congr) return 0;
        TcTerm leaf = CON("ev.check",binary(e,e->fuel,false));
        if (a != inferred) congr = CON("ev.trans",a,leaf,congr);
        if (b != type) congr = CON("ev.trans",b,congr,leaf);
    }
    return congr ? CON("ev.cast",inferred,sort,congr,proof) : 0;
}

static bool propose_conversion(Export *e, const World *world, TcTerm decl) {
    TcTerms *t = e->terms;
    bool theorem = head(e,decl,"d.thm",4);
    if (!theorem && !(head(e,decl,"d.defn",5) && tc_item(t,decl,5) == CON("safety.safe")))
        return false;
    TcTerm pg = e->projection, env = CON("env.host"), eqs = CON("eqns.host");
    TcTerm ops = e->ops, ext = flag(e,true), ctx = CON("lds.nil");
    TcTerm kx = CON("kx",ext,pg,env,eqs,ops,tc_item(t,decl,2),CON("safety.safe"));
    TcTerm type = tc_item(t,decl,3), value = tc_item(t,decl,4);
    TcTerm universe = theorem ? CON("lv.zero") : sort_at(e,world,kx,ctx,type);
    if (!universe) return false;
    TcTerm leaf = CON("ev.check",binary(e,e->fuel,false));
    Terms levels = {0};
    bool accepted = false;
    while (head(e,type,"e.pi",2) && head(e,value,"e.lam",2)) {
        TcTerm a = tc_item(t,value,1);
        if (a != tc_item(t,type,1)) goto done;
        TcTerm level = sort_at(e,world,kx,ctx,a);
        if (!level || !append(e,&levels,level)) goto done;
        ctx = CON("lds.cons",CON("ld.c",a),ctx);
        type = tc_item(t,type,2);
        value = tc_item(t,value,2);
    }
    TcTerm proof = check_at(e,world,kx,ctx,value,type,e->fuel > UINT32_MAX ? UINT32_MAX : (unsigned)e->fuel);
    if (!proof || proof == leaf) goto done;
    for (size_t i = levels.size; i; --i) proof = CON("ev.lam",levels.data[i-1],leaf,proof);
    TcTerm request = CON("judge.safe",ext,pg,env,eqs,ops,universe,leaf,proof,decl);
    accepted = checked(e,world,text(e,"Yes"),request) == CON("yes");
done:
    free(e->pairs.slots);
    e->pairs = (TcTripleMemo){0};
    free(levels.data);
    return accepted;
}

static TcTerm policy(Export *e) {
    return CON("pol.mk",flag(e,false),flag(e,false),
        e->admission != CETTA_LEAN_PROFILE_SEALED ? CON("opt.none",CON("Names")) : CON("opt.some",CON("Names"),CON("names.nil")));
}

static bool admit(Export *e, const World *world, TcTerm decl) {
    TcTerm ext = flag(e,true), pg = e->projection, env = CON("env.host");
    TcTerm eqs = CON("eqns.host"), ops = e->ops, fuel = binary(e,e->fuel,false);
    TcTerm value = checked(e,world,text(e,"Bool"),CON("decl.check",ext,pg,policy(e),env,eqs,ops,fuel,decl));
    if (!value) return false;
    if (value == flag(e,false)) {
        TcTerm why = checked(e,world,text(e,"Diagnosis"),CON("decl.diagnose",ext,pg,env,eqs,ops,fuel,decl));
        if (!why) return false;
        if (why == CON("dg.valueOut") || why == CON("dg.typeOut") || why == CON("dg.blockOut"))
            return decline(e,"kernel-fuel");
        if (why == CON("dg.typeNo")) return stop(e,"refused","type-check");
        if (why == CON("dg.valueNo"))
            return propose_conversion(e,world,decl) || stop(e,"refused","value-check");
        if (why == CON("dg.block")) return stop(e,"refused","block-check");
        if (why == CON("dg.side")) return stop(e,"refused","side-condition");
        return decline(e,"undetermined-refusal");
    }
    if (value != flag(e,true)) return stop(e,"fault","unexpected-answer");
    return true;
}

/* Admission and fidelity are different questions. Replay reconstructs
 * the number of indices, auxiliary types and recursion flags from the
 * checked declaration. A disagreement on a derived field is observable,
 * but only the generated value enters the history. Constructors and
 * recursors, including their computation rules, must agree exactly. */
static bool compare_infos(Export *e, const World *world, TcTerm decl, TcTerm records,
                          Terms *publication) {
    TcTerm infos = checked(e,world,text(e,"ConstInfos"),CON("decl.infos",decl));
    if (!infos) return false;
    if (infos == records) return true;
    TcTerms *t = e->terms;
    size_t i = 0;
    while (head(e,infos,"cis.cons",2) && head(e,records,"cis.cons",2)) {
        TcTerm a = tc_item(t,infos,1), b = tc_item(t,records,1);
        if (a != b) {
            if (head(e,a,"ci.recInfo",11) && head(e,b,"ci.recInfo",11)) {
                if (tc_item(t,a,7) != tc_item(t,b,7)) return stop(e,"refused","recursor-motives");
                if (tc_item(t,a,9) != tc_item(t,b,9)) return stop(e,"refused","recursor-rules");
                return stop(e,"refused","recursor-signature");
            }
            if (!publication || i >= publication->size || !head(e,a,"ci.inductInfo",11) ||
                !head(e,b,"ci.inductInfo",11)) return stop(e,"refused","installation-mismatch");
            for (size_t j = 1; j <= 11; ++j)
                if (j != 5 && j != 6 && j != 9 && j != 10 && tc_item(t,a,j) != tc_item(t,b,j))
                    return stop(e,"refused","inductive-signature");
            if (e->version->declares_features) {
                for (size_t j = 1; j <= 11; ++j)
                    if (j != 10 && tc_item(t,a,j) != tc_item(t,b,j))
                        return stop(e,"refused","inductive-signature");
            } else e->recomputed_metadata = true;
            publication->data[i] = a;
        }
        ++i;
        infos = tc_item(t,infos,2);
        records = tc_item(t,records,2);
    }
    return infos == records || stop(e,"refused","installation-mismatch");
}

static bool check_equation(Export *e, const World *world, TcTerm env, TcTerm rule);

static bool install_rules(Export *e, const World *world, TcTerm decl, TcTerm restored) {
    TcTerm equations = checked(e,world,text(e,"Eqns"),CON("decl.eqns",decl));
    if (!equations) return false;
    while (equations != CON("eqns.nil")) {
        if (tc_length(e->terms,equations) != 3 || tc_item(e->terms,equations,0) != text(e,"eqns.cons"))
            return stop(e,"fault","equation-list");
        TcTerm rule = tc_item(e->terms,equations,1);
        if (restored && !check_equation(e,world,restored,rule)) return false;
        TcTerm opt = checked(e,world,CON("Opt",CON("Name")),CON("eqn.head",rule));
        if (!opt) return false;
        if (opt != CON("opt.none",CON("Name"))) {
            if (tc_length(e->terms,opt) != 3 || tc_item(e->terms,opt,0) != text(e,"opt.some"))
                return stop(e,"fault","equation-head");
            if (!append(e,&e->rules,tc_item(e->terms,opt,2)) || !append(e,&e->rules,rule) ||
                !append(e,&e->roots,rule)) return false;
        }
        equations = tc_item(e->terms,equations,2);
    }
    return true;
}


/* The presentation checks each suggested operation with arithmetic
 * disabled in the prior world. A proof survives extension of the prefix
 * (LiteralAdmission.later). All proposals together leave at least one
 * quarter of the available work for the declaration itself. */
static bool literal_operations(Export *e, const World *world) {
    uint64_t reserve = e->left - e->left / 4 * 3;
    for (size_t i = 0; i < e->operations; ++i) {
        Operation *op = &e->operation[i];
        if (op->requested != e->scope || op->licensed) continue;
        size_t j = 0;
        while (j < e->history.size && tc_item(e->terms,e->history.data[j],1) != op->name) ++j;
        if (j == e->history.size) continue;
        TcTerm request = CON("op.admit",CON("env.host"),CON("eqns.host"),
                             binary(e,e->fuel,false),op->tag);
        if (e->left <= reserve) break;
        TcCheckedCall answer = call(e,world,text(e,"Bool"),request,e->left - reserve);
        if (answer.status == TC_CALL_FAILED) return stop(e,"fault","kernel-replay");
        if (answer.status != TC_CALL_CHECKED || answer.value != flag(e,true)) continue;
        op->licensed = true;
        e->ops = CON("ops.cons",op->tag,e->ops);
        if (!append(e,&e->roots,e->ops)) return false;
    }
    return !e->outcome;
}

static bool check(Export *e, const World *world, TcTerm decl, TcTerm records) {
    return literal_operations(e,world) && admit(e,world,decl) &&
           compare_infos(e,world,decl,records,NULL) &&
           install_rules(e,world,decl,0);
}


/* The logical view is an observation over the current prefix. Only an
 * installed signature can produce a constant fact. The level facts come
 * from positive equivalence calls inside the checked kernel witness. */
static size_t read_size(void *ptr) { return ((Export *)ptr)->facts.size; }
static uint64_t revision(void *ptr) { return ((Export *)ptr)->checked; }

static TcStoreStatus read_fact(void *ptr, TcDecideScope *scope, TcTerms *terms,
                               TcOccurrence position, TcTerm *value) {
    (void)scope;
    Export *e = ptr;
    if (terms != e->terms || position >= e->facts.size) return TC_STORE_END;
    *value = e->facts.data[position];
    return TC_STORE_READY;
}

static bool unique(Export *e, Terms *xs, TcTerm x) {
    for (size_t i = 0; i < xs->size; ++i) if (xs->data[i] == x) return true;
    return append(e,xs,x);
}

static bool head(Export *e, TcTerm x, const char *name, uint32_t arity) {
    return tc_length(e->terms,x) == arity+1 && tc_item(e->terms,x,0) == text(e,name);
}

static TcTerm read_level(Export *e, TcTerm l) {
    TcTerms *t = e->terms;
    if (!e->left) return 0;
    --e->left;
    if (head(e,l,"lv.zero",0)) return CON("lean:zero");
    if (head(e,l,"lv.param",1)) {
        uint64_t i = 0;
        TcTerm n = tc_item(t,l,1);
        while (head(e,n,"nat.s",1)) { ++i; n = tc_item(t,n,1); }
        return i < e->params.size && head(e,n,"nat.z",0) ?
            CON("lean:param",tc_integer(t,(int64_t)i)) : 0;
    }
    if (head(e,l,"lv.succ",1)) {
        TcTerm a = read_level(e,tc_item(t,l,1));
        return a ? CON("lean:succ",a) : 0;
    }
    bool maximum = head(e,l,"lv.max",2);
    if (!maximum && !head(e,l,"lv.imax",2)) return 0;
    TcTerm a = read_level(e,tc_item(t,l,1)), b = read_level(e,tc_item(t,l,2));
    return a && b ? CON(maximum ? "lean:max" : "lean:imax",a,b) : 0;
}

static bool level_fact(Export *e, TcTerm x, TcTerm y) {
    if (!x || !y) return decline(e,"level-readback");
    return unique(e,&e->facts,FORM(symbol(e,"LeanLevel"),x,y)) &&
           unique(e,&e->hints,x) && unique(e,&e->hints,y) &&
           unique(e,&e->hints,CON("lean:sort",x)) && unique(e,&e->hints,CON("lean:sort",y));
}

/* Traverse the actual proof DAG. A textual tree or a list of successful
 * speculative calls would include work outside the admitted derivation. */
static bool observe_levels(Export *e, TcTerm checked_claim) {
    TcTerms *t = e->terms;
    TcTerm z = CON("lean:zero"), s = CON("lean:succ",z);
    e->hints.size = 0;
    if (!append(e,&e->hints,z) || !append(e,&e->hints,s) || !level_fact(e,z,z)) return false;
    size_t extent = tc_terms_extent(t);
    unsigned char *seen = calloc(extent,1);
    if (!seen) return fault(e);
    bool ok = append(e,&e->stack,checked_claim);
    while (ok && e->stack.size) {
        TcTerm node = e->stack.data[--e->stack.size];
        if (node >= extent) { ok = false; break; }
        if (seen[node]) continue;
        seen[node] = 1;
        if (!e->left) { ok = decline(e,"proof-observation-budget"); break; }
        --e->left;
        if (tc_form_head(t,node,"step") && tc_length(t,node) == 5 &&
            head(e,tc_item(t,node,2),"lv.equiv",2) && tc_item(t,node,3) == flag(e,true)) {
            TcTerm req = tc_item(t,node,2);
            TcTerm left = read_level(e,tc_item(t,req,1));
            TcTerm right = read_level(e,tc_item(t,req,2));
            if (!level_fact(e,left,right)) { ok = false; break; }
        }
        for (uint32_t j = 0; j < tc_length(t,node); ++j) {
            TcTerm child = tc_item(t,node,j);
            if (tc_length(t,child) && !append(e,&e->stack,child)) { ok = false; break; }
        }
    }
    free(seen);
    return ok;
}

/* Only a proof and its own ordered premises are written. Its conclusion
 * is taken independently from the export's two arguments. */
static bool write_equality(Export *e, FILE *out, const TcJudgmentRead *read,
                           TcTerm value, TcTerm type, TcSpelling names, TcSpelling annotation) {
    fputs(" (read-judgment ",out);
    if (!tc_judgment_write_answer(read,0,out)) return false;
    fputs(" (conclusion (eq ",out);
    tc_print_spelling(e->terms,value,names,out);
    fputc(' ',out);
    tc_print_spelling(e->terms,value,names,out);
    fputc(' ',out);
    tc_print_spelling(e->terms,type,annotation,out);
    fputs(")))",out);
    return !ferror(out);
}

static bool equality(Export *e, TcTerm value, TcTerm type, TcSpelling value_names,
                     TcSpelling type_names, FILE *out) {
    TcJudgmentStore store = {.ops = {.store=e,.import=read_fact}, .size=read_size,
                             .revision=revision,.stable_imports=true};
    TcTerm args[] = {value,value,type};
    TcSpelling labels[] = {0,value_names,value_names,type_names};
    TcJudgmentGoal goal = {.name="eq",.arguments=args,.count=3,
                           .suggested=e->hints.data,.suggestions=(uint32_t)e->hints.size,
                           .spellings=tc_spell(e->terms,0,NULL,0,labels,4),.shared=true};
    if (!e->left) return decline(e,"logic-budget");
    TcInterpretation how = {.budget=e->left};
    TcJudgmentRead *read = tc_judgment_read_goal(e->judgments,e->logic_program,&how,&store,&goal);
    if (!read) return decline(e,"logic-formation");
    size_t used;
    TcJudgmentReadStatus status = tc_judgment_read_advance(read,SIZE_MAX,&used);
    if (used > e->left) used = e->left;
    e->left -= used;
    e->work += used;
    TcJudgmentResult result = {0};
    bool finished = status == TC_JUDGMENT_READ_FINISHED && tc_judgment_read_result(read,&result);
    TcJudgmentAnswer root;
    bool answered = finished && result.verdict == TC_JUDGMENT_ANSWERED &&
        result.answers && tc_judgment_read_answer(read,0,&root) && root.evidence;
    if (answered && out && !write_equality(e,out,read,value,type,value_names,type_names))
        answered = stop(e,"fault","write-derivation");
    tc_judgment_read_close(read);
    if (!answered) return decline(e,!finished || result.verdict == TC_JUDGMENT_INCOMPLETE ?
                                   "logic-budget" : "logic-unresolved");
    ++e->derived;
    return true;
}

/* Store occurrences are numbered in prefix order. A consumer keeps the
 * installed constants, appends the local facts for both proofs, then drops
 * them before installing this theorem. No prior proof is copied. */
static bool check_logic(Export *e, TcTerm name, Node *type, Node *value) {
    if (!type->logical || !value || !value->logical) return decline(e,"logic-fragment");
    size_t prefix = e->facts.size;
    if (!observe_levels(e,e->decl_claim)) return false;
    FILE *out = NULL;
    if (e->output) {
        out = open_memstream(&e->packet,&e->packet_size);
        if (!out) return fault(e);
        fprintf(out,"(theorem %zu %zu ",e->checked+1,e->line);
        tc_print(e->terms,name,out);
        fprintf(out," %zu (facts",e->params.size);
        for (size_t i = prefix; i < e->facts.size; ++i) {
            fputs(" (put ",out);
            tc_print(e->terms,e->facts.data[i],out);
            fputc(')',out);
        }
        fputc(')',out);
    }
    bool ok = equality(e,type->logical,CON("lean:sort",CON("lean:zero")),type->spelling,0,out) &&
              equality(e,value->logical,type->logical,value->spelling,type->spelling,out);
    e->facts.size = prefix;
    if (ok && !e->params.size) {
        TcTerm empty = FORM(FORM(symbol(e,"Vec"),text(e,"Level")));
        TcTerm c = CON("lean:const",name,empty);
        TcTerm fact = FORM(symbol(e,"LeanConstant"),c,type->logical);
        ok = fact && append(e,&e->facts,fact) && append(e,&e->roots,fact);
        if (ok && out) {
            fputs(" (put ",out);
            tc_print(e->terms,fact,out);
            fputc(')',out);
        }
    }
    if (out) {
        fputs(")\n",out);
        bool failed = ferror(out);
        if (fclose(out) || failed) return stop(e,"fault","write-derivation");
    }
    return ok;
}

static bool parameters(Export *e, Atom *record) {
    Atom *levels = array(field(record,"levelParams"));
    if (!levels) return malformed(e);
    ++e->scope;
    e->params.size = 0;
    for (size_t i = 0; i < levels->expr.len; ++i) {
        TcTerm n;
        if (!prior(e,levels->expr.elems[i],&e->names,&n)) return false;
        for (size_t j = 0; j < i; ++j)
            if (e->params.data[j] == n) return stop(e,"rejected","duplicate-level-parameter");
        if (!append(e,&e->params,n)) return false;
    }
    return true;
}

/* A name with one component. */
static TcTerm short_name(Export *e, const char *s) {
    return CON("lean:str",CON("lean:anonymous"),FORM(FORM(symbol(e,"Free"),text(e,"Text")),text(e,s)));
}

/* The level of the sort into which a recursor goes: u, or the first of u_1,
 * u_2 and so on that the type does not have. */
static TcTerm elimination_name(Export *e, const Terms *levels) {
    char spelling[24] = "u";
    for (size_t i = 1;; ++i) {
        TcTerm name = short_name(e,spelling);
        size_t j = 0;
        while (j < levels->size && levels->data[j] != name) ++j;
        if (j == levels->size) return name;
        snprintf(spelling,sizeof spelling,"u_%zu",i);
    }
}

/* The definition of the kernel has numbers for the level parameters, and
 * Lean also compares their names. All records of a block have the LEVELS of
 * its first type, and a recursor can have one more in front. */
static bool same_levels(Export *e, const Terms *levels, bool recursor) {
    size_t own = recursor && e->params.size == levels->size + 1;
    bool same = e->params.size == levels->size + own;
    for (size_t i = 0; same && i < levels->size; ++i) same = e->params.data[i + own] == levels->data[i];
    TcTerm name = same && own ? elimination_name(e,levels) : 0;
    if (same && own && !name) return fault(e);
    return (same && (!own || e->params.data[0] == name)) || stop(e,"refused","level-parameters");
}

/* An inductive block is one publication. The input supplies two things:
 * the source telescopes from which we construct a candidate and the full
 * records that the installed block must reproduce. No exported recursor
 * enters the world while checking its own declaration. */
static TcTerm list(Export *e, const char *cons, const char *nil, const Terms *xs) {
    TcTerm result = CON(nil);
    for (size_t i = xs->size; i; --i) result = CON(cons,xs->data[i-1],result);
    return result;
}

static TcTerm number_field(Export *e, Atom *record, const char *key) {
    uint64_t n;
    if (!natural(field(record,key),&n) || n >= UINT32_MAX) { malformed(e); return 0; }
    return count(e,n);
}

static TcTerm flag_field(Export *e, Atom *record, const char *key) {
    bool b;
    if (!boolean(field(record,key),&b)) { malformed(e); return 0; }
    return flag(e,b);
}

static TcTerm code_field(Export *e, Atom *record, const char *field_name) {
    TcTerm x;
    return prior(e,field(record,field_name),&e->names,&x) ? name_code(e,x) : 0;
}

static TcTerm names_field(Export *e, Atom *record, const char *key) {
    Atom *a = array(field(record,key));
    if (!a) { malformed(e); return 0; }
    TcTerm result = CON("names.nil");
    for (size_t i = a->expr.len; i; --i) {
        TcTerm name;
        if (!prior(e,a->expr.elems[i-1],&e->names,&name)) return 0;
        result = CON("names.cons",name_code(e,name),result);
    }
    return result;
}

static TcTerm rule_list(Export *e, Atom *a) {
    if (!a) { malformed(e); return 0; }
    TcTerm result = CON("rules.nil");
    for (size_t i = a->expr.len; i; --i) {
        Atom *r = a->expr.elems[i-1];
        if (!fields(e,r,"ctor nfields rhs")) return 0;
        Node *rhs = expression(e,field(r,"rhs"));
        if (!rhs) return 0;
        TcTerm ctor = code_field(e,r,"ctor"), nf = number_field(e,r,"nfields");
        result = CON("rules.cons",CON("rr.mk",ctor,nf,rhs->kernel),result);
    }
    return result;
}

enum BlockPart { TYPE_FORMER, CONSTRUCTOR, RECURSOR };

static TcTerm exported_record(Export *e, Atom *a, enum BlockPart kind) {
    static const char *const keys[] = {
        "name type levelParams isUnsafe all ctors numParams numIndices numNested isRec isReflexive",
        "name type levelParams isUnsafe induct cidx numFields numParams",
        "name type levelParams isUnsafe all numParams numIndices numMotives numMinors k rules"
    };
    const char *fields_for = keys[kind];
    if (kind == TYPE_FORMER && e->version->declares_features)
        fields_for = "name type levelParams isUnsafe all ctors numParams numIndices numNested "
                     "isRec isImpredicative hasLargeElim isK hasProjections hasEta";
    if (!fields(e,a,fields_for)) return 0;
    TcTerm safe = flag_field(e,a,"isUnsafe");
    if (safe != flag(e,false)) { stop(e,"refused","unsafe-block"); return 0; }
    if (!parameters(e,a)) return 0;
    TcTerm key = code_field(e,a,"name"), u = count(e,e->params.size);
    Node *type = expression(e,field(a,"type"));
    if (!type || !key || !u) return 0;
    if (kind != RECURSOR && type->reserved_aux) {
        stop(e,"refused","reserved-nested-name");
        return 0;
    }
    TcTerm np = number_field(e,a,"numParams");
    if (kind == CONSTRUCTOR) {
        TcTerm owner = code_field(e,a,"induct"), idx = number_field(e,a,"cidx");
        TcTerm nf = number_field(e,a,"numFields");
        return CON("ci.ctorInfo",key,u,type->kernel,owner,idx,np,nf,safe);
    }
    TcTerm all = names_field(e,a,"all"), ni = number_field(e,a,"numIndices");
    if (kind == TYPE_FORMER) {
        TcTerm nested = number_field(e,a,"numNested");
        TcTerm ctors = names_field(e,a,"ctors"), rec = flag_field(e,a,"isRec");
        TcTerm refl;
        if (e->version->declares_features) {
            TcTerm fs = CON("rev.flags",flag_field(e,a,"isImpredicative"),
                flag_field(e,a,"hasLargeElim"),flag_field(e,a,"isK"),
                flag_field(e,a,"hasProjections"),flag_field(e,a,"hasEta"));
            if (!fs || !append(e,&e->permissions,FORM(symbol(e,"tuple"),key,fs))) return 0;
            /* No reflexivity bit is exported. Publication takes the generated one. */
            refl = flag(e,false);
        } else refl = flag_field(e,a,"isReflexive");
        return CON("ci.inductInfo",key,u,type->kernel,np,ni,nested,all,ctors,rec,refl,safe);
    }
    TcTerm motives = number_field(e,a,"numMotives"), minors = number_field(e,a,"numMinors");
    TcTerm rules = rule_list(e,array(field(a,"rules"))), k = flag_field(e,a,"k");
    return CON("ci.recInfo",key,u,type->kernel,all,np,ni,motives,minors,rules,k,safe);
}

static TcTerm telescope(Export *e, TcTerm type, Terms *domains) {
    while (head(e,type,"e.pi",2)) {
        if (!append(e,domains,tc_item(e->terms,type,1))) return 0;
        type = tc_item(e->terms,type,2);
    }
    return type;
}

/* KernelRead.consume. Only fully applied annotations at the head of
 * a local type are consumed. The original constructor and family types
 * stay in the declaration, where fieldClaims and typeClaims check them. */
static TcTerm local_type(Export *e, TcTerm t) {
    while (head(e,t,"e.app",2)) {
        TcTerm fn = tc_item(e->terms,t,1);
        bool two = head(e,fn,"e.app",2);
        TcTerm op = two ? tc_item(e->terms,fn,1) : fn;
        if (!head(e,op,"e.const",2)) break;
        TcTerm key = tc_item(e->terms,op,1);
        if (two) {
            if (key != e->opt_param && key != e->auto_param) break;
            t = tc_item(e->terms,fn,2);
        } else {
            if (key != e->out_param && key != e->semi_out_param) break;
            t = tc_item(e->terms,t,2);
        }
    }
    return t;
}

static TcTerm context(Export *e, TcTerm env, TcTerm uvars) {
    return CON("kx",flag(e,true),e->projection,env,CON("eqns.host"),
               CON("ops.nil"),uvars,CON("safety.safe"));
}

/* A family can compute its next binder or its result sort. Only the
 * earlier environment is available during this computation. */
static TcTerm family_level(Export *e, const World *world, TcTerm uvars,
                           TcTerm type, Terms *domains) {
    TcTerm ctx = CON("lds.nil");
    for (;;) {
        if (!head(e,type,"e.pi",2) && !head(e,type,"e.sort",1)) {
            TcTerm kx = context(e,CON("env.host"),uvars);
            type = answer_expr(e,world,kx,CON("task.whnfTy",ctx,type));
            if (!type) { stop(e,"refused","type-telescope"); return 0; }
        }
        if (head(e,type,"e.sort",1)) return tc_item(e->terms,type,1);
        if (!head(e,type,"e.pi",2)) { stop(e,"refused","type-telescope"); return 0; }
        TcTerm d = local_type(e,tc_item(e->terms,type,1));
        if (!append(e,domains,d)) return 0;
        ctx = CON("lds.cons",CON("ld.c",d),ctx);
        if (!ctx) return 0;
        type = tc_item(e->terms,type,2);
    }
}

static TcTerm expressions(Export *e, const Terms *xs, size_t start, size_t end) {
    TcTerm result = CON("es.nil");
    for (size_t i = end; i > start; --i) result = CON("es.cons",xs->data[i-1],result);
    return result;
}

static TcTerm result_spine(Export *e, TcTerm value, size_t params, TcTerm *indices) {
    Terms args = {0};
    while (head(e,value,"e.app",2)) {
        if (!append(e,&args,tc_item(e->terms,value,2))) { free(args.data); return 0; }
        value = tc_item(e->terms,value,1);
    }
    *indices = CON("es.nil");
    for (size_t i = params; i < args.size; ++i)
        *indices = CON("es.cons",args.data[i-params],*indices);
    free(args.data);
    return head(e,value,"e.const",2) ? tc_item(e->terms,value,1) : 0;
}

static TcTerm recursion_kind(Export *e, const World *world, TcTerm kx, TcTerm ctx,
                             const Terms *names, size_t params, TcTerm domain) {
    Terms xs = {0};
    TcTerm result = domain, args = 0;
    /* A cast may expose another product. Keep opening it in the new
     * context. The block claims check the entire proposed telescope. */
    while (result) {
        if (head(e,result,"e.app",2) || head(e,result,"e.let",3)) {
            TcTerm reduced = answer_expr(e,world,kx,CON("task.whnfTy",ctx,result));
            if (reduced) result = reduced;
        }
        if (!head(e,result,"e.pi",2)) break;
        TcTerm binder = local_type(e,tc_item(e->terms,result,1));
        if (!append(e,&xs,binder)) { free(xs.data); return 0; }
        ctx = CON("lds.cons",CON("ld.c",binder),ctx);
        result = tc_item(e->terms,result,2);
    }
    TcTerm family = result ? result_spine(e,result,params,&args) : 0;
    TcTerm kind = CON("fk.nonrec");
    for (size_t i = 0; i < names->size; i++) if (names->data[i] == family) {
        TcTerm index = count(e,i);
        kind = CON("fk.rec",expressions(e,&xs,0,xs.size),index,args);
        break;
    }
    free(xs.data);
    return kind;
}

#include "lean_nested.inc"

/* The field levels are proposals from the authored sort checker, used in
 * the actual block check below. Its temporary assumptions have only the
 * types of the candidate family, with no constructors or computation rules. */
static TcTerm constructor(Export *e, const World *world, TcTerm kx, const Terms *families,
                          TcTerm owner, const Constructor *ctor, size_t params, TcTerm *restored) {
    Terms inputs = {0}, fs = {0}, source = {0}, public_fs = {0};
    TcTerm answer = 0, indices = 0;
    TcTerm result = telescope(e,ctor->type,&inputs);
    if (restored && (!telescope(e,ctor->source,&source) || source.size != inputs.size)) {
        stop(e,"refused","restored-telescope");
        goto done;
    }
    /* A generated constructor ends in a literal application of its owner.
     * Reducing an unrelated head here would silently change the record. */
    if (!result || params > inputs.size || result_spine(e,result,params,&indices) != owner) {
        stop(e,"refused","constructor-result");
        goto done;
    }
    TcTerm ctx = CON("lds.nil");
    for (size_t i = 0; i < inputs.size; ++i) {
        TcTerm dom = inputs.data[i], local = local_type(e,dom);
        if (i >= params) {
            /* Infer the level of the declared field, including the
             * default expression. Only the local binder drops the annotation. */
            TcTerm level = sort_at(e,world,kx,ctx,dom);
            if (!level) { stop(e,"refused","field-sort"); goto done; }
            TcTerm kind = recursion_kind(e,world,kx,ctx,families,params,local);
            TcTerm item = CON("field.mk",dom,local,level,kind);
            if (!append(e,&fs,item)) goto done;
            if (restored) {
                /* The ordinary block check forbids a mutual occurrence
                 * in the recursive prefix or the result indices. Hence
                 * only the field type and the constructor name change. */
                TcTerm raw = source.data[i];
                if (!append(e,&public_fs,CON("field.mk",raw,local_type(e,raw),level,kind))) goto done;
            }
        }
        ctx = CON("lds.cons",CON("ld.c",local),ctx);
    }
    TcTerm binders = expressions(e,&inputs,0,params);
    if (restored)
        *restored = CON("ctor.mk",ctor->public_name,binders,
                        list(e,"fields.cons","fields.nil",&public_fs),indices);
    answer = CON("ctor.mk",ctor->name,binders,
                 list(e,"fields.cons","fields.nil",&fs),indices);
done:
    free(inputs.data);
    free(fs.data);
    free(source.data);
    free(public_fs.data);
    return answer;
}

static bool inductive(Export *e, Atom *a) {
    if (!fields(e,a,"types ctors recs")) return false;
    Atom *ts = array(field(a,"types")), *cs = array(field(a,"ctors")), *rs = array(field(a,"recs"));
    if (!ts || !cs || !rs || !ts->expr.len) return malformed(e);
    uint64_t params;
    if (!natural(field(ts->expr.elems[0],"numParams"),&params) || params > UINT32_MAX)
        return malformed(e);
    Terms records = {0}, names = {0}, types = {0}, domains = {0}, ctors = {0}, levels = {0};
    /* A transitional 3.1 stream can select explicit features on its
     * first block only. All families in it must use one complete layout. */
    static const char *const features[] = {
        "isImpredicative","hasLargeElim","isK","hasProjections","hasEta"
    };
    for (size_t i = 0; i < ts->expr.len; ++i) {
        Atom *family = ts->expr.elems[i];
        unsigned count = 0;
        for (size_t j = 0; j < sizeof features / sizeof *features; ++j)
            count += field(family,features[j]) != NULL;
        if (count && (count != 5 || field(family,"isReflexive"))) return malformed(e);
        if (count && !e->version->declares_features) {
            if (i || e->checked) return stop(e,"refused","mixed-inductive-features");
            if (!e->editions) return decline(e,"export-version");
            e->version = lean_version("3.2.0");
            e->projection = 0;
        }
        if (!count && e->version->declares_features) return stop(e,"refused","missing-inductive-features");
    }
    size_t start_features = e->permissions.size;
    Terms public_types = {0}, public_ctors = {0};
    Expansion b = {.originals=ts->expr.len,.params=params};
    Atom *parts[] = {ts,cs,rs};
    bool ok = false;
    e->left = e->budget;
    for (int j = 0; j < 3; j++) {
        for (size_t i = 0; i < parts[j]->expr.len; ++i) {
            TcTerm ci = exported_record(e,parts[j]->expr.elems[i],(enum BlockPart)j);
            if (!ci || !append(e,&records,ci) || !append(e,&names,tc_item(e->terms,ci,1))) goto done;
            for (size_t n = 0; !j && !i && n < e->params.size; ++n)
                if (!append(e,&levels,e->params.data[n])) goto done;
            if (!same_levels(e,&levels,j == RECURSOR)) goto done;
        }
    }
    if (!snapshot(e,&names,&b.world) || !expand(e,&b,&records,cs->expr.len) ||
        !bind_recursors(e,&b,ts,&records,b.originals+cs->expr.len)) goto done;
    bool nested = b.originals < b.names.size;
    size_t public_features = e->permissions.size;
    if (nested && e->version->declares_features) {
        for (size_t i = b.originals; i < b.names.size; ++i) {
            TcTerm owner = tc_item(e->terms,b.types[i].container,1);
            TcTerm fs = checked(e,&b.world,text(e,"Features"),CON("rev.auxiliary",b.names.data[0],owner));
            if (!fs || !append(e,&e->permissions,FORM(symbol(e,"tuple"),b.names.data[i],fs))) goto done;
        }
    }
    if (!snapshot(e,&names,&b.world)) goto done;
    World world = b.world;
    if (nested) {
        size_t public_count = e->recursors.size;
        for (size_t i = b.originals; i < b.names.size; ++i) {
            TcTerm rec = private_key(e);
            if (!append(e,&names,b.names.data[i]) || !append(e,&names,rec) ||
                !recursor_name(e,b.names.data[i],0,rec)) goto done;
            for (size_t j = 0; j < b.types[i].size; ++j)
                if (!append(e,&names,b.types[i].ctors[j].name)) goto done;
        }
        if (!snapshot(e,&names,&world)) goto done;
        e->recursors.size = public_count;
    }
    TcTerm env = CON("env.host");
    for (size_t i = 0; i < b.names.size; ++i) {
        TcTerm assumption = CON("ci.axiomInfo",b.names.data[i],b.uvars,b.types[i].type,flag(e,false));
        env = CON("env.ext",assumption,env);
    }
    TcTerm kx = context(e,env,b.uvars);
    TcTerm shared = expressions(e,&b.domains,0,params);
    for (size_t i = 0; i < b.names.size; ++i) {
        TcTerm name = b.names.data[i], type = b.types[i].type;
        domains.size = ctors.size = public_ctors.size = 0;
        TcTerm level = i ? family_level(e,&world,b.uvars,type,&domains) : b.first_level;
        const Terms *telescope_domains = i ? &domains : &b.domains;
        if (!level) goto done;
        if (params > telescope_domains->size) {
            stop(e,"refused","inductive-parameters");
            goto done;
        }
        for (size_t j = 0; j < b.types[i].size; ++j) {
            TcTerm public_ctor = 0;
            TcTerm c = constructor(e,&world,kx,&b.names,name,&b.types[i].ctors[j],params,
                                   nested ? &public_ctor : NULL);
            if (!c || !append(e,&ctors,c) || (nested && !append(e,&public_ctors,public_ctor))) goto done;
        }
        TcTerm ix = expressions(e,telescope_domains,params,telescope_domains->size);
        TcTerm item = CON("ity.mk",name,type,ix,level,list(e,"ctors.cons","ctors.nil",&ctors),
                          CON("cont.none"));
        if (!append(e,&types,item)) goto done;
        if (nested) {
            TcTerm public_item = CON("ity.mk",name,type,ix,level,
                list(e,"ctors.cons","ctors.nil",&public_ctors),b.types[i].container);
            if (!append(e,&public_types,public_item)) goto done;
        }
    }
    TcTerm block = CON("ind.decl",b.uvars,shared,list(e,"itys.cons","itys.nil",&types));
    TcTerm decl = CON("d.induct",flag(e,false),block);
    if (!decl || e->outcome) goto done;
    if (e->version->declares_features &&
        checked(e,&world,text(e,"Bool"),CON("rev.block",block)) != flag(e,true)) {
        stop(e,"refused","inductive-features");
        goto done;
    }
    if (!admit(e,&world,decl)) goto done;
    if (nested) {
        block = CON("ind.decl",b.uvars,shared,list(e,"itys.cons","itys.nil",&public_types));
        decl = CON("d.induct",flag(e,false),block);
    }
    TcTerm restored = 0;
    if (!compare_infos(e,&b.world,decl,list(e,"cis.cons","cis.nil",&records),&records) ||
        (nested && !recheck(e,&b,&records,&restored)) ||
        !install_rules(e,&b.world,decl,restored)) goto done;
    for (size_t i = 0; i < records.size; ++i)
        if (!append(e,&e->history,records.data[i]) || !append(e,&e->roots,records.data[i])) goto done;
    e->permissions.size = public_features;
    for (size_t i = start_features; i < public_features; ++i)
        if (!append(e,&e->roots,e->permissions.data[i])) goto done;
    ++e->checked;
    ok = tc_terms_collect(e->terms,e->pinned,e->roots.data,e->roots.size) || fault(e);
done:
    if (!ok) e->permissions.size = start_features;
    free(records.data); free(names.data); free_expansion(&b);
    free(public_types.data); free(public_ctors.data);
    free(types.data); free(domains.data); free(ctors.data); free(levels.data);
    return ok;
}

/* A descriptor may precede the type. It confers no lookup or computation
 * rights. The type record alone installs all four constants atomically. */
static bool quotient(Export *e, Atom *record) {
    static const char *const kind[] = {"type","ctor","lift","ind"};
    static const char *const tag[] = {"qk.type","qk.ctor","qk.lift","qk.ind"};
    if (!fields(e,record,"name kind levelParams type") || !parameters(e,record)) return false;
    Atom *kind_atom = field(record,"kind");
    size_t slot = 4;
    for (size_t i = 0; i < 4; ++i) if (is(kind_atom,kind[i])) { slot = i; break; }
    if (slot == 4) return malformed(e);
    if (e->quot_seen & (1u << slot)) return stop(e,"rejected","duplicate-quotient");
    e->left = e->budget;
    Node *type = expression(e,field(record,"type"));
    if (!type) return false;
    TcTerm key = code_field(e,record,"name"), u = count(e,e->params.size);
    if (!u || !key) return false;
    TcTerm supplied = CON("ci.quotInfo",key,u,type->kernel,CON(tag[slot]));
    if (e->outcome) return false;
    /* Check the export spelling before erasing the binder names.
     * The kernel signature below checks the arity and bound occurrences. */
    for (size_t i = 0; i < e->params.size; ++i) {
        if (e->params.data[i] != short_name(e,i ? "v" : "u"))
            return stop(e,"refused","quotient-signature");
    }
    if (!e->quotient) {
        size_t n = 5;
        for (size_t i = 0; i < e->history.size; ++i)
            if (tc_item(e->terms,e->history.data[i],1) == e->quot_names[4]) { n = 4; break; }
        World world;
        if (!snapshot(e,&(Terms){.data=e->quot_names,.size=n},&world)) return false;
        TcTerm decl = CON("d.quot");
        if (!slot && !admit(e,&world,decl)) return false;
        TcTerm infos = checked(e,&world,text(e,"ConstInfos"),CON("decl.infos",decl));
        if (!infos) return false;
        TcTerm canonical[4];
        for (size_t j = 0; j < 4; ++j) {
            if (!head(e,infos,"cis.cons",2)) return stop(e,"fault","quotient-infos");
            canonical[j] = tc_item(e->terms,infos,1);
            infos = tc_item(e->terms,infos,2);
        }
        if (infos != CON("cis.nil")) return stop(e,"fault","quotient-infos");
        if (supplied != canonical[slot]) return stop(e,"refused","quotient-signature");
        if (slot) {
            e->quot_seen |= (uint8_t)(1u << slot);
            return tc_terms_collect(e->terms,e->pinned,e->roots.data,e->roots.size) || fault(e);
        }
        if (!install_rules(e,&world,decl,0)) return false;
        for (size_t j = 0; j < 4; ++j) {
            e->quot_records[j] = canonical[j];
            if (!append(e,&e->history,canonical[j]) || !append(e,&e->roots,canonical[j]))
                return false;
        }
        ++e->checked;
        e->quotient = true;
    } else if (supplied != e->quot_records[slot]) {
        return stop(e,"refused","quotient-signature");
    }
    e->quot_seen |= (uint8_t)(1u << slot);
    return tc_terms_collect(e->terms,e->pinned,e->roots.data,e->roots.size) || fault(e);
}

/* A standard axiom names a statement and prerequisites in the checked
 * prefix. Compare the whole vector requested by the presentation. */
static bool axiom_statement(Export *e, const World *world, TcTerm key, TcTerm u,
                            TcTerm type, bool *extra) {
    if (e->admission == CETTA_LEAN_PROFILE_SEALED) return true;
    TcTerm req = checked(e,world,text(e,"Requirement"),CON("ax.statement",key));
    if (!req) return false;
    if (req == CON("ax.extra")) {
        if (e->admission != CETTA_LEAN_PROFILE_OPEN) return stop(e,"refused","extra-axiom");
        *extra = true;
        return true;
    }
    TcTerms *t = e->terms;
    if (!head(e,req,"ax.require",4)) return stop(e,"fault","axiom-answer");
    if (tc_item(t,req,1) != flag(e,true) || tc_item(t,req,2) != u || tc_item(t,req,3) != type)
        return stop(e,"refused","axiom-statement");
    TcTerm records = tc_item(t,req,4);
    while (head(e,records,"cis.cons",2)) {
        TcTerm record = tc_item(t,records,1);
        size_t i = 0;
        while (i < e->history.size && e->history.data[i] != record) ++i;
        if (i == e->history.size) return stop(e,"refused","axiom-prerequisite");
        records = tc_item(t,records,2);
    }
    return records == CON("cis.nil") || stop(e,"fault","axiom-records");
}

static bool declaration(Export *e, const char *kind, Atom *record) {
    e->lookups.size = 0;
    e->uses_literals = false;
    /* Every accepted logical declaration must supply both formation and
     * value evidence. Extension rules require their own interpretations. */
    if (e->logic_program && strcmp(kind,"thm")) return decline(e,"logic-fragment");
    if (!strcmp(kind,"quot")) return quotient(e,record);
    if (!strcmp(kind,"inductive")) return inductive(e,record);
    bool thm = !strcmp(kind,"thm"), ax = !strcmp(kind,"axiom"), def = !strcmp(kind,"def");
    bool opaque = !strcmp(kind,"opaque");
    if (!thm && !ax && !def && !opaque) return malformed(e);
    const char *allowed = thm ? "name type levelParams value all" :
                          ax ? "name type levelParams isUnsafe" :
                          def ? "name type levelParams value safety hints all" :
                                "name type levelParams value isUnsafe all";
    if (!fields(e,record,allowed)) return false;
    TcTerm name;
    if (!prior(e,field(record,"name"),&e->names,&name)) return false;
    TcTerm key = name_code(e,name);
    if (!ax) {
        Atom *all = array(field(record,"all"));
        /* For individual definitions, theorems and opaque declarations
         * the "all" list records elaborator metadata. Resolve it without
         * installing them or granting recursive access to any body. */
        if (!all) return malformed(e);
        for (size_t i = 0; i < all->expr.len; ++i) {
            TcTerm entry;
            if (!prior(e,all->expr.elems[i],&e->names,&entry)) return false;
        }
    }
    if (def && !is(field(record,"safety"),"safe")) {
        Atom *mode = field(record,"safety");
        if (!is(mode,"unsafe") && !is(mode,"partial")) return malformed(e);
        e->left = e->budget;
        World world;
        if (!snapshot(e,&(Terms){.data=&key,.size=1},&world)) return false;
        TcTerm safety = CON(is(mode,"unsafe") ? "safety.unsafe" : "safety.partial");
        TcTerm allowed = checked(e,&world,text(e,"Bool"),
            CON("pol.safetyAllowed",policy(e),safety));
        if (allowed == flag(e,false)) return stop(e,"refused","definition-safety");
        return decline(e,"definition-safety");
    }
    if (def) {
        Atom *hints = field(record,"hints");
        uint64_t unused;
        if (!is(hints,"abbrev") && !is(hints,"opaque") &&
            (!fields(e,hints,"regular") || !height(field(hints,"regular"),&unused))) return malformed(e);
    }
    if (ax || (opaque && field(record,"isUnsafe"))) {
        bool unsafe;
        if (!boolean(field(record,"isUnsafe"),&unsafe)) return malformed(e);
        if (unsafe) return stop(e,"refused","unsafe-declaration");
    }
    e->left = e->budget;
    if (!parameters(e,record)) return false;
    TcTerm u = count(e,e->params.size);
    Node *type = expression(e,field(record,"type"));
    if (!type) return false;
    Node *body_node = ax ? NULL : expression(e,field(record,"value"));
    if (!ax && !body_node) return false;
    TcTerm ty = type->kernel, value = ax ? 0 : body_node->kernel;
    TcTerm decl, expected;
    if (ax) {
        decl = CON("d.axiom",key,u,ty,flag(e,false));
        expected = CON("ci.axiomInfo",key,u,ty,flag(e,false));
    } else if (thm) {
        decl = CON("d.thm",key,u,ty,value);
        expected = CON("ci.thmInfo",key,u,ty,value);
    } else if (def) {
        decl = CON("d.defn",key,u,ty,value,CON("safety.safe"));
        expected = CON("ci.defnInfo",key,u,ty,value,CON("safety.safe"));
    } else {
        decl = CON("d.opaque",key,u,ty,value,flag(e,false));
        expected = CON("ci.opaqueInfo",key,u,ty,value,flag(e,false));
    }
    World world;
    bool extra = false;
    if (!decl || !expected || !snapshot(e,&(Terms){.data=&key,.size=1},&world) ||
        (ax && !axiom_statement(e,&world,key,u,ty,&extra)) ||
        !check(e,&world,decl,CON("cis.cons",expected,CON("cis.nil")))) return false;
    if (e->logic_program && !check_logic(e,name,type,body_node)) return false;
    if (!append(e,&e->history,expected) || !append(e,&e->roots,expected)) return false;
    if (extra && !append(e,&e->assumptions,name)) return false;
    ++e->checked;
    /* The reader's DAG holds source indices, never references into a
     * per-line JSON arena. Reclaim temporary derivations after publication. */
    if (!tc_terms_collect(e->terms,e->pinned,e->roots.data,e->roots.size)) return fault(e);
    if (e->output) {
        if (!e->packet || fwrite(e->packet,1,e->packet_size,e->output) != e->packet_size ||
            fflush(e->output)) return stop(e,"fault","write-derivation");
        free(e->packet);
        e->packet = NULL;
        e->packet_size = 0;
    }
    return true;
}

static bool consume(void *context, Atom *value, size_t line) {
    Export *e = context;
    if (e->outcome) return false;
    if (line != e->line+1) return malformed(e);
    e->line = line;
    Atom *obj = body(value,"JsonObject");
    if (!obj || !obj->expr.len || obj->expr.len > 2) return malformed(e);
    Atom *meta = field(value,"meta");
    if (meta) {
        if (e->meta || line != 1 || obj->expr.len != 1) return malformed(e);
        /* The stream accepts exactly these two export schemas. A known
         * schema with an unknown compiler revision is a separate outcome. */
        Atom *format = field(meta,"format");
        const char *schema = string(field(format,"version"));
        if (!schema || !*schema) return malformed(e);
        if (strcmp(schema,"3.1.0") && strcmp(schema,"3.2.0"))
            return stop(e,"rejected","incompatible-format");
        e->version = header_version(meta, NULL);
        if (!e->version || (e->version->declares_features && !e->editions))
            return decline(e,"export-version");
        e->meta = true;
        return true;
    }
    if (!e->meta) return malformed(e);
    if (obj->expr.len == 2) {
        if (field(value,"in")) return fields(e,value,"in str num") && name_record(e,value);
        if (field(value,"il")) return fields(e,value,"il param succ max imax") && level_record(e,value);
        if (field(value,"ie"))
            return fields(e,value,"ie bvar sort const app lam forallE letE natVal strVal byteArrayVal proj") &&
                   expression_record(e,value);
        return malformed(e);
    }
    Atom **pair = obj->expr.elems[0]->expr.elems;
    const char *kind = string(pair[1]);
    return kind ? declaration(e,kind,pair[2]) : malformed(e);
}

static void release(Export *e) {
    free(e->packet);
    tc_functional_free(e->plan);
    tc_judgments_free(e->judgments);
    if (e->logic_program) tc_program_free(e->logic_program);
    free(e->hints.data); free(e->facts.data); free(e->permissions.data); free(e->assumptions.data);
    if (e->kernel) tc_program_free(e->kernel);
    if (e->terms) tc_terms_free(e->terms);
    free(e->keys.data); free(e->texts.data); free(e->utf8.data); free(e->lookups.data);
    free_index(&e->names); free(e->ids.slots);
    free_index(&e->levels); free_index(&e->exprs); free(e->edges.data);
    free(e->params.data); free(e->history.data); free(e->roots.data);
    free(e->stack.data); free(e->node);
    free(e->rules.data); free(e->recursors.data);
}

static bool prepare(Export *e, const char *source) {
    e->terms = tc_terms_new();
    if (!e->terms) return fault(e);
    TcDeclarations d = {0};
    TcSyntaxError err = {0};
    e->kernel = tc_read_program(e->terms,source,strlen(source),&d,&err);
    bool plain = e->kernel && !d.judgments && !d.goal.source && !d.proof_claim &&
                 !d.has_region && !d.has_backend && (!d.has_step || d.step == TC_STEP_ONE);
    tc_judgments_free(d.judgments);
    free(d.region);
    if (!plain) return stop(e,"fault","kernel-presentation");
    e->plan = tc_functional_prepare(e->terms,e->kernel);
    if (!e->plan || !builtins(e)) return fault(e);
    tc_functional_share(e->plan);
    if (*e->logic) {
        TcDeclarations logic = {0};
        e->logic_program = tc_read_program(e->terms,e->logic,strlen(e->logic),&logic,&err);
        free(logic.region);
        e->judgments = logic.judgments;
        if (!e->logic_program || !e->judgments) return stop(e,"fault","logic-presentation");
    }
    e->pinned = tc_terms_extent(e->terms);
    return true;
}

/* Keep name components separate: a dot in a string is not a namespace
 * boundary, and a numeric component is not a decimal string. */
static Atom *assumptions(Arena *arena, Export *e) {
    TcTerms *t = e->terms;
    size_t n = e->assumptions.size;
    Atom **names = arena_alloc(arena,(n+1)*sizeof(*names));
    names[0] = atom_symbol(arena,"Assuming");
    for (size_t i = 0; i < n; ++i) {
        TcTerm name = e->assumptions.data[i];
        size_t depth = 0;
        for (TcTerm p = name; tc_length(t,p) == 3; p = tc_item(t,p,1)) ++depth;
        Atom **parts = arena_alloc(arena,depth*sizeof(*parts));
        for (size_t j = depth; j; --j, name = tc_item(t,name,1)) {
            TcTerm part = tc_item(t,name,2);
            size_t len;
            if (tc_kind(t,part) == TC_INTEGER) parts[j-1] = atom_int(arena,tc_value(t,part));
            else if (tc_kind(t,part) == TC_BIG_INTEGER) {
                const char *digits = tc_bytes(t,part,&len);
                char *copy = arena_alloc(arena,len+1);
                memcpy(copy,digits,len);
                copy[len] = 0;
                parts[j-1] = atom_bigint(arena,copy);
            } else {
                const char *str = tc_bytes(t,tc_item(t,part,1),&len);
                parts[j-1] = atom_string_n(arena,str,len);
            }
        }
        names[i+1] = atom_expr(arena,parts,(CettaExprLen)depth);
    }
    return atom_expr(arena,names,(CettaExprLen)(n+1));
}

Atom *cetta_lean_authored(Arena *arena, const char *path, const char *kernel,
                          const char *logic, CettaLeanProfile admission, uint64_t fuel, uint64_t budget,
                          const char *output) {
    Export e = {.fuel=fuel,.budget=budget,.left=budget,.admission=admission,.logic=logic};
    if (prepare(&e,kernel)) {
        FILE *input = !strcmp(path,"-") ? stdin : fopen(path,"rb");
        if (!input) stop(&e,"fault","open-input");
        else if (output && (!e.logic_program || !(e.output = fopen(output,"wbx"))))
            stop(&e,"fault","open-output");
        else {
            size_t failed = 0;
            char err[160] = {0};
            CettaJsonRuntimeV1Status status = CETTA_JSON_RUNTIME_V1_OK;
            bool ok = cetta_json_direct_v1_scan_lines(input,true,false,0,false,consume,NULL,&e,
                                                       &failed,&status,err,sizeof err);
            if (!ok && !e.outcome) {
                if (ferror(input)) stop(&e,"fault","read-input");
                else if (status == CETTA_JSON_RUNTIME_V1_RESOURCE_LIMIT) decline(&e,"json-budget");
                else if (status == CETTA_JSON_RUNTIME_V1_ALLOCATION_FAILURE ||
                         status == CETTA_JSON_RUNTIME_V1_INTERNAL_FAILURE) stop(&e,"fault","json-reader");
                else { e.line = failed; malformed(&e); }
            } else if (e.quot_seen && !e.quotient) stop(&e,"refused","missing-quotient-type");
            else if (!e.meta || !e.checked) stop(&e,"rejected","empty-export");
        }
        if (input && input != stdin) fclose(input);
        if (e.output) {
            if (!e.outcome && fprintf(e.output,"(complete %zu %zu)\n",e.checked,e.line) < 0)
                stop(&e,"fault","write-derivation");
            if (fclose(e.output)) stop(&e,"fault","write-derivation");
        }
    }
    Atom *fields[] = {
        atom_symbol(arena,"LeanGSLT"), atom_symbol(arena,e.outcome ? e.outcome : "accepted"),
        atom_int(arena,(int64_t)e.checked), atom_int(arena,(int64_t)e.line),
        atom_int(arena,(int64_t)e.derived), atom_int(arena,(int64_t)e.calls),
        atom_int(arena,(int64_t)e.hits), atom_int(arena,(int64_t)e.work),
        atom_symbol(arena,e.reason ? e.reason :
                    e.recomputed_metadata ? "recomputed-inductive-metadata" : "complete"),
        e.assumptions.size ? assumptions(arena,&e) : NULL
    };
    release(&e);
    return atom_expr(arena,fields,fields[9] ? 10 : 9);
}

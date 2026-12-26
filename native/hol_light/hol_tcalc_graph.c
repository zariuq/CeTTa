#define _GNU_SOURCE
#include "hol_tcalc_graph.h"
#include "hol_graph_store.h"
#include "seal.h"
#include "../kernel/proof_worker.h"
#include "../open_memstream_v1.h"

#include <inttypes.h>
#include <limits.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef enum { SESSION, DAG, FLAT, FRAME, TYPE, TERM, THEOREM } Sort;
typedef enum { GOOD, DECLINED, DOWN, NO_MEMORY, LIMITED, INTERRUPTED, DISAGREEMENT } Result;
typedef struct {
    atomic_size_t refs;
    pthread_mutex_t lock;
    HolGraphStore *native;
    ProofWorker channel;
    bool managed;
} GraphSession;

typedef struct {
    atomic_size_t refs;
    GraphSession *worker;
    Sort sort;
    uint32_t id;
} Value;

typedef HolGraphReply Reply;

static CettaSealBrandCell brand_cell = CETTA_SEAL_BRAND_CELL_INIT("hol-tcalc-graph");
static const char payload_kind;

static Atom *error(Arena *a, const char *kind, const char *message) {
    Atom *items[] = {atom_symbol(a, kind), atom_string(a, message)};
    return atom_expr(a, items, 2);
}

static Atom *refused(Arena *a, const char *why) { return error(a, "hol:refused", why); }

static const char *word(Atom *a) {
    if (!a) return NULL;
    if (a->kind == ATOM_SYMBOL) return atom_name_cstr(a);
    if (a->kind == ATOM_GROUNDED && a->ground.gkind == GV_STRING &&
        !memchr(a->ground.sval, 0, atom_string_len(a))) return a->ground.sval;
    return NULL;
}

static void session_release(GraphSession *w) {
    if (atomic_fetch_sub(&w->refs, 1) != 1) return;
    hol_graph_store_free(w->native);
    proof_worker_close(&w->channel, false);
    pthread_mutex_destroy(&w->lock);
    free(w);
}

static Result command(GraphSession *,HolGraphOp,const char *,const uint32_t *,size_t,uint32_t *);
static bool connected(const GraphSession *w) { return w->native || w->channel.input; }
static void disconnect(GraphSession *w) {
    hol_graph_store_free(w->native); w->native=NULL;
    proof_worker_close(&w->channel,true);
}
static Result native_status(HolStatus status) {
    switch (status) {
    case HOL_OK: return GOOD;
    case HOL_NOMEM: return NO_MEMORY;
    case HOL_LIMIT: return LIMITED;
    case HOL_DISAGREEMENT: return DISAGREEMENT;
    case HOL_INTERRUPTED: return INTERRUPTED;
    default: return DECLINED;
    }
}

static void retain(void *p) {
    Value *v = p;
    if (atomic_fetch_add(&v->refs, 1) == SIZE_MAX) abort();
}

static void release(void *p) {
    Value *v = p;
    if (atomic_fetch_sub(&v->refs, 1) != 1) return;
    GraphSession *w = v->worker;
    if (v->id && w->managed) {
        pthread_mutex_lock(&w->lock);
        if (connected(w) && command(w,HG_RELEASE,NULL,&v->id,1,NULL) != GOOD) disconnect(w);
        pthread_mutex_unlock(&w->lock);
    }
    session_release(w);
    free(v);
}

static Atom *value(Arena *a, GraphSession *w, Sort sort, uint32_t id) {
    CettaSealObject *brand = cetta_seal_brand_get(&brand_cell, NULL);
    Value *v = brand ? malloc(sizeof *v) : NULL;
    if (!v) return NULL;
    /* A seal owns one retain, even when another seal designates the same
       numeric address. Copies of the seal share its native Value. */
    if (id && w->managed && command(w,HG_RETAIN,NULL,&id,1,NULL) != GOOD) {
        free(v);
        return NULL;
    }
    atomic_init(&v->refs, 1);
    v->worker = w; v->sort = sort; v->id = id;
    if (atomic_fetch_add(&w->refs, 1) == SIZE_MAX) abort();
    CettaSealNativePayload payload = {&payload_kind, v, retain, release};
    CettaSealObject *box = NULL;
    Atom *result = NULL;
    if (cetta_seal_native(brand, &payload, &box) == CETTA_SEAL_OK) {
        result = cetta_seal_object_atom(a, box);
        cetta_seal_release(box);
    }
    release(v);
    return result;
}

static Value *get(Atom *a) {
    CettaSealObject *brand = cetta_seal_brand_get(&brand_cell, NULL);
    void *p = NULL;
    if (!a || !brand || cetta_seal_unseal_native(brand, cetta_seal_atom_object(a),
                                                  &payload_kind, &p) != CETTA_SEAL_OK) return NULL;
    return p;
}

/* A seal, and both seals of a type definition, are acquired before an
   inference can publish. Binding a fresh native entry is allocation-free. */
static Result attach(Atom *reserved, uint32_t id) {
    Value *v=get(reserved);
    if (!v || !id || v->id) return DOWN;
    if (v->worker->managed) {
        Result r=command(v->worker,HG_RETAIN,NULL,&id,1,NULL);
        if (r!=GOOD) return r;
    }
    v->id=id;
    return GOOD;
}
static bool view(Sort kind) { return kind == DAG || kind == FLAT || kind == FRAME; }
static bool origin(Sort kind) { return kind == SESSION || view(kind); }

static bool start(GraphSession *w, const char *program, const char *policy) {
    char *argv[] = {(char *)program, "--live", "--policy", (char *)policy, NULL};
    if (!proof_worker_open(&w->channel,program,argv)) return false;
    if (proof_worker_exchange(&w->channel,"MANAGED\n",8)) {
        if (!strcmp(w->channel.line,"OK")) { w->managed=true; return true; }
        if (!strcmp(w->channel.line,"REFUSED")) return true; /* original v1 worker */
    }
    disconnect(w);
    return false;
}

static Result parse_reply(GraphSession *w, bool ports, Reply *out) {
    char *s = w->channel.line;
    if (!strcmp(s, "REFUSED")) return DECLINED;
    if (strncmp(s, "OK", 2) || (s[2] && s[2] != ' ')) return DOWN;
    s += 2;
    if (ports) {
        if (*s != ' ') return DOWN;
        const char *name = ++s;
        while ((*s >= 'A' && *s <= 'Z') || *s == '_') ++s;
        size_t length = (size_t)(s - name);
        if (!length || length >= sizeof out->rule || (*s && *s != ' ')) return DOWN;
        memcpy(out->rule, name, length);
        out->rule[length] = 0;
    }
    size_t count = 0;
    for (const char *p = s; *p; ++p) count += *p == ' ';
    if (!count) return GOOD;
    if (count > SIZE_MAX / sizeof *out->words) return NO_MEMORY;
    out->words = malloc(count * sizeof *out->words);
    if (!out->words) return NO_MEMORY;
    for (size_t i = 0; i < count; ++i) {
        if (*s++ != ' ' || *s < '0' || *s > '9') return DOWN;
        uint64_t n = 0;
        do {
            unsigned d = (unsigned)(*s++ - '0');
            if (n > (UINT64_MAX - d) / 10) return DOWN;
            n = n * 10 + d;
        } while (*s >= '0' && *s <= '9');
        out->words[i] = n;
    }
    if (*s) return DOWN;
    out->count = count;
    return GOOD;
}

/* Every verb and rule comes from a fixed table; user names are hex-encoded. */
static const char *const wire_ops[] = {
    [HG_RETAIN]="RETAIN",
    [HG_RELEASE]="RELEASE",
    [HG_DAG]="DAG",
    [HG_FLAT_SET]="FLAT SET",
    [HG_FLAT]="FLAT",
    [HG_FLAT_CLEAR]="FLAT CLEAR",
    [HG_FRAME_BEGIN]="FRAME BEGIN",
    [HG_FRAME_CITE]="FRAME CITE",
    [HG_FRAME_RETURN]="FRAME RETURN",
    [HG_FRAME_CANCEL]="FRAME CANCEL",
    [HG_SUPPORT]="SUPPORT",
    [HG_COLLECT]="COLLECT",
    [HG_STATS]="STATS",
    [HG_PORTS]="PORTS",
    [HG_HYPS]="HYPS",
    [HG_DEST_EQ]="DEST_EQ",
    [HG_DEST_LAM]="DEST_LAM",
    [HG_DEST_APP]="DEST_APP",
    [HG_DEFINE]="DEFINE",
    [HG_NEW_TYPE]="NEW_TYPE",
    [HG_NEW_CONST]="NEW_CONST",
    [HG_TYPE_ARITY]="TYPE_ARITY",
    [HG_CONST_TYPE]="CONST_TYPE",
    [HG_AXIOM]="AXIOM",
    [HG_TYPEDEF]="TYPEDEF",
    [HG_TYPEOF]="TYPEOF",
    [HG_ACONV]="ACONV",
    [HG_CONCL]="CONCL",
    [HG_TYVAR]="TYVAR",
    [HG_TYPE]="TYPE",
    [HG_CONST]="CONST",
    [HG_VAR]="VAR",
    [HG_APP]="APP",
    [HG_LAM]="LAM",
    [HG_EQ]="EQ",
};

static Result request(GraphSession *w, HolGraphOp op, const char *name, HolGraphRule rule,
                      const uint32_t *args, size_t n, Reply *out) {
    *out = (Reply){0};
    if (w->native) return native_status(hol_graph_store_call(w->native,op,name,rule,args,n,out));
    if (!w->channel.input) return DOWN;
    char *text = NULL;
    size_t len = 0;
    FILE *mem = cetta_open_memstream_v1(&text, &len, NULL);
    if (!mem) return NO_MEMORY;
    bool ok = fputs(wire_ops[op], mem) != EOF && (!name || fprintf(mem, " %s", name) >= 0);
    for (size_t i = 0; ok && i < n; ++i) ok = fprintf(mem, " %" PRIu32, args[i]) >= 0;
    ok = ok && fputc('\n', mem) != EOF;
    if (fclose(mem) || !ok) { free(text); return NO_MEMORY; }
    ok = proof_worker_exchange(&w->channel,text,len);
    free(text);
    Result r = ok ? parse_reply(w, op==HG_PORTS, out) : DOWN;
    if (r == DOWN) disconnect(w);
    return r;
}

static Result rule_command(GraphSession *w, HolGraphOp op, const char *name, HolGraphRule rule,
                      const uint32_t *args, size_t n, uint32_t *id) {
    Reply reply;
    Result r = request(w, op, name, rule, args, n, &reply);
    if (r == GOOD && (reply.count != (size_t)(id != NULL) ||
                      (id && (!reply.words[0] || reply.words[0] > UINT32_MAX)))) {
        disconnect(w); r = DOWN;
    }
    if (r == GOOD && id) *id = (uint32_t)reply.words[0];
    free(reply.words);
    return r;
}

static Result command(GraphSession *w, HolGraphOp op, const char *name,
                      const uint32_t *args, size_t n, uint32_t *out) {
    return rule_command(w,op,name,HGR_NONE,args,n,out);
}

static char *hex_name(const char *s) {
    static const char digits[] = "0123456789abcdef";
    size_t n = strlen(s);
    if (!n) return strdup("-");
    if (n > (SIZE_MAX - 1) / 2) return NULL;
    char *result = malloc(2*n + 1);
    if (!result) return NULL;
    for (size_t i = 0; i < n; ++i) {
        unsigned b = (unsigned char)s[i];
        result[2*i] = digits[b >> 4]; result[2*i+1] = digits[b & 15];
    }
    result[2*n] = 0;
    return result;
}

static Atom *outcome(Arena *a, Result r, Atom *out) {
    if (r == GOOD && out) return out;
    if (r == DISAGREEMENT) return error(a,"hol:error","the Transform firing and the kernel disagree");
    if (r == DECLINED) return refused(a, "Transform refused this HOL operation");
    if (r == LIMITED || r == INTERRUPTED)
        return error(a,"hol:incomplete",r == LIMITED ? "kernel resource limit" : "kernel interrupted");
    return error(a,"hol:error",r == DOWN ? "HOL graph session unavailable" : "graph handle allocation");
}

static bool typed(GraphSession *w, Atom *a, Sort kind, uint32_t *id) {
    Value *v = get(a);
    if (!v || v->worker != w || v->sort != kind) return false;
    *id = v->id;
    return true;
}

typedef struct {
    const char *name;
    size_t arity;
    Sort first, rest;
    bool map;
    HolGraphRule code;
} Rule;
static const Rule rules[] = {
    {"REFL",1,TERM,TERM,false,HGR_REFL},{"ASSUME",1,TERM,TERM,false,HGR_ASSUME},{"BETA",1,TERM,TERM,false,HGR_BETA},
    {"TRANS",2,THEOREM,THEOREM,false,HGR_TRANS},{"MK_COMB",2,THEOREM,THEOREM,false,HGR_MK_COMB},
    {"EQ_MP",2,THEOREM,THEOREM,false,HGR_EQ_MP},{"DEDUCT",2,THEOREM,THEOREM,false,HGR_DEDUCT},
    {"ABS",2,TERM,THEOREM,false,HGR_ABS},{"INST",1,THEOREM,TERM,true,HGR_INST},{"INST_TYPE",1,THEOREM,TYPE,true,HGR_INST_TYPE},
};

static const Rule *find_rule(const char *name) {
    for (size_t i = 0; i < sizeof rules/sizeof rules[0]; ++i)
        if (!strcmp(name, rules[i].name)) return &rules[i];
    return NULL;
}

static const Rule *find_cause(const char *name) {
    static const Rule declarations[] = {
        {"DEFINE",1,TERM,TERM,false,HGR_NONE},{"AXIOM",1,TERM,TERM,false,HGR_NONE},
        {"TYPEDEF_ABS",1,THEOREM,THEOREM,false,HGR_NONE},{"TYPEDEF_REP",1,THEOREM,THEOREM,false,HGR_NONE}
    };
    const Rule *r = find_rule(name);
    if (r) return r;
    for (size_t i = 0; i < sizeof declarations/sizeof declarations[0]; ++i)
        if (!strcmp(name,declarations[i].name)) return &declarations[i];
    return NULL;
}

static bool arity(const Rule *rule, size_t n) {
    return n >= rule->arity && (rule->map ? (n - rule->arity) % 2 == 0 : n == rule->arity);
}

static Result infer(GraphSession *w, Sort mode, const char *rule, Atom *args, uint32_t *out) {
    const Rule *spec = find_rule(rule);
    if (!spec || args->kind != ATOM_EXPR) return DECLINED;
    size_t n = args->expr.len;
    if (!arity(spec,n)) return DECLINED;
    if (n > UINT32_MAX || n >= SIZE_MAX / sizeof(uint32_t)) return DECLINED;
    uint32_t *ids = malloc((n + 1) * sizeof *ids);
    if (!ids) return NO_MEMORY;
    Result r = GOOD;
    for (size_t i = 0; r == GOOD && i < n; ++i)
        if (!typed(w,args->expr.elems[i],i ? spec->rest : spec->first,&ids[i])) r = DECLINED;
    if (r == GOOD && (mode == SESSION || mode == DAG)) {
        r = rule_command(w,HG_DAG,rule,spec->code,ids,n,out);
    } else if (r == GOOD && mode == FLAT) {
        for (size_t i = 0; r == GOOD && i < n; ++i) {
            const uint32_t pair[] = {(uint32_t)i, ids[i]};
            r = command(w,HG_FLAT_SET,NULL,pair,2,NULL);
        }
        if (r == GOOD) {
            ids[0] = (uint32_t)n;
            for (size_t i = 0; i < n; ++i) ids[i+1] = (uint32_t)i;
            r = rule_command(w,HG_FLAT,rule,spec->code,ids,n+1,out);
        }
        /* These are scratch registers for one public inference. A successful
           result is pinned before the session lock is released. */
        if (w->managed && connected(w) && command(w,HG_FLAT_CLEAR,NULL,NULL,0,NULL) != GOOD) {
            disconnect(w); r=DOWN;
        }
    } else if (r == GOOD && mode == FRAME) {
        uint32_t count = (uint32_t)n;
        r = rule_command(w,HG_FRAME_BEGIN,rule,spec->code,&count,1,NULL);
        if (r == GOOD) {
            for (size_t i = 0; r == GOOD && i < n; ++i) r = command(w,HG_FRAME_CITE,NULL,&ids[i],1,NULL);
            if (r == GOOD) r = command(w,HG_FRAME_RETURN,NULL,NULL,0,out);
            if (r != GOOD && connected(w)) {
                Result cleanup = command(w,HG_FRAME_CANCEL,NULL,NULL,0,NULL);
                if (cleanup != GOOD) { disconnect(w); r = DOWN; }
            }
        }
    }
    free(ids);
    return r;
}

static Atom *unsigned_number(Arena *a,uint64_t x) {
    if (x<=INT64_MAX) return atom_int(a,(int64_t)x);
    char decimal[32];
    snprintf(decimal,sizeof decimal,"%" PRIu64,x);
    return atom_bigint(a,decimal);
}

static Atom *observe(Arena *a, Value *v, const char *op) {
    GraphSession *w = v->worker;
    bool collecting = !strcmp(op,"collect");
    bool stats = collecting || !strcmp(op,"stats");
    if (collecting && !w->managed) return refused(a,"worker does not support root collection");
    bool ports = !strcmp(op,"ports");
    bool support = !strcmp(op,"support");
    HolGraphOp verb = support ? HG_SUPPORT : collecting ? HG_COLLECT : stats ? HG_STATS : ports ? HG_PORTS : !strcmp(op,"hyps") ? HG_HYPS :
                       !strcmp(op,"dest-eq") ? HG_DEST_EQ : !strcmp(op,"dest-lam") ? HG_DEST_LAM : HG_DEST_APP;
    bool two = verb>=HG_DEST_EQ && verb<=HG_DEST_APP;
    Reply reply;
    Result r = request(w,verb,NULL,HGR_NONE,stats ? NULL : &v->id,stats ? 0 : 1,&reply);
    Atom *out = NULL;
    size_t n = reply.count;
    const Rule *rule = ports ? find_cause(reply.rule) : NULL;
    if (r == GOOD && ((stats && n != (collecting ? 6u : 3u)) || (two && n != 2) ||
                      (ports && (!rule || !arity(rule,n))) ||
                      n > UINT32_MAX - (size_t)ports || n > SIZE_MAX / sizeof(Atom *) - (size_t)ports))
        r = DOWN;
    size_t length = n + (size_t)ports;
    Atom **xs = NULL;
    if (r == GOOD && length && !(xs = calloc(length,sizeof *xs))) r = NO_MEMORY;
    if (r == GOOD && ports) xs[0] = atom_symbol(a,rule->name);
    for (size_t i = 0; r == GOOD && i < n; ++i) {
        uint64_t x = reply.words[i];
        Atom *item;
        if (support) {
            if (!x || x > UINT32_MAX) { r = DOWN; break; }
            item = atom_int(a,(int64_t)x);
        } else if (stats) {
            item=unsigned_number(a,x);
        } else if (x && x <= UINT32_MAX)
            item = value(a,w,ports ? (i ? rule->rest : rule->first) : TERM,(uint32_t)x);
        else { r = DOWN; break; }
        if (!item) r = NO_MEMORY;
        else xs[i + (size_t)ports] = item;
    }
    if (r == GOOD) out = atom_expr(a,xs,(CettaExprLen)length);
    if (r == DOWN) disconnect(w);
    free(xs); free(reply.words);
    return outcome(a,r,out);
}

static Atom *declare(Arena *a, GraphSession *w, const char *op, Atom **args, uint32_t n) {
    uint32_t operand = 0, id = 0;
    Result r = DECLINED;
    if (!strcmp(op,"define")) {
        if (n!=2 || !typed(w,args[1],TERM,&operand)) return outcome(a,DECLINED,NULL);
        Atom *reserved=value(a,w,THEOREM,0);
        if (!reserved) return outcome(a,NO_MEMORY,NULL);
        r=command(w,HG_DEFINE,NULL,&operand,1,&id);
        if (r==GOOD) r=attach(reserved,id);
        return outcome(a,r,reserved);
    }
    const char *name = n > 1 ? word(args[1]) : NULL;
    if (!name) return refused(a,"expected declaration name");
    char *wire = w->native ? NULL : hex_name(name);
    if (!w->native && !wire) return outcome(a,NO_MEMORY,NULL);
    const char *hex = w->native ? name : wire;
    Atom *out = NULL;
    if (!strcmp(op,"new-type") && n == 3 && args[2]->kind == ATOM_GROUNDED &&
        args[2]->ground.gkind == GV_INT && args[2]->ground.ival >= 0 && args[2]->ground.ival <= UINT32_MAX) {
        operand = (uint32_t)args[2]->ground.ival;
        out=atom_bool(a,true);
        r=out ? command(w,HG_NEW_TYPE,hex,&operand,1,NULL) : NO_MEMORY;
    } else if (!strcmp(op,"new-const") && n == 3 && typed(w,args[2],TYPE,&operand)) {
        out=atom_bool(a,true);
        r=out ? command(w,HG_NEW_CONST,hex,&operand,1,NULL) : NO_MEMORY;
    } else if (!strcmp(op,"type-arity") && n == 2) {
        Reply reply;
        r = request(w,HG_TYPE_ARITY,hex,HGR_NONE,NULL,0,&reply);
        if (r == GOOD && (reply.count != 1 || reply.words[0] > UINT32_MAX)) { disconnect(w); r = DOWN; }
        if (r == GOOD) out = atom_int(a,(int64_t)reply.words[0]);
        free(reply.words);
    } else if (!strcmp(op,"const-type") && n == 2) {
        r = command(w,HG_CONST_TYPE,hex,NULL,0,&id);
        if (r == GOOD) out = value(a,w,TYPE,id);
    } else if (!strcmp(op,"axiom") && n == 3 && typed(w,args[2],TERM,&operand)) {
        out=value(a,w,THEOREM,0);
        r=out ? command(w,HG_AXIOM,hex,&operand,1,&id) : NO_MEMORY;
        if (r==GOOD) r=attach(out,id);
    } else if (!strcmp(op,"typedef") && n == 5 && word(args[2]) && word(args[3]) && typed(w,args[4],THEOREM,&operand)) {
        Atom *pair[]={value(a,w,THEOREM,0),value(a,w,THEOREM,0)};
        if (pair[0] && pair[1]) out=atom_expr(a,pair,2);
        Reply reply={0};
        if (!out) r=NO_MEMORY;
        else if (w->native) {
            r=native_status(hol_graph_store_typedef(w->native,name,word(args[2]),word(args[3]),operand,&reply));
        } else {
            char *abs=hex_name(word(args[2])), *rep=hex_name(word(args[3])), *names=NULL;
            r=NO_MEMORY;
            if (abs && rep && asprintf(&names,"%s %s %s",hex,abs,rep)>=0)
                r=request(w,HG_TYPEDEF,names,HGR_NONE,&operand,1,&reply);
            free(names); free(abs); free(rep);
        }
        if (r==GOOD && (reply.count!=2 || !reply.words[0] || !reply.words[1] ||
            reply.words[0]>UINT32_MAX || reply.words[1]>UINT32_MAX)) { disconnect(w); r=DOWN; }
        if (r==GOOD) {
            r=attach(pair[0],(uint32_t)reply.words[0]);
            if (r==GOOD) r=attach(pair[1],(uint32_t)reply.words[1]);
        }
        free(reply.words);
    }
    free(wire);
    return outcome(a,r,out);
}

static Atom *call(Arena *a, const char *op, Value *v, Atom **args, uint32_t n) {
    GraphSession *w = v->worker;
    if (n == 1 && !strcmp(op,"id") && !origin(v->sort)) return atom_int(a,v->id);
    if (n == 2 && !strcmp(op,"same")) {
        Value *other = get(args[1]);
        return atom_bool(a,other && other->worker == w && other->sort == v->sort && other->id == v->id);
    }
    if (!connected(w)) return outcome(a,DOWN,NULL);
    if (origin(v->sort) && n==1 && !strcmp(op,"physical-stats")) {
        if (!w->native) return refused(a,"native Transform commit statistics require the in-process session");
        Reply reply={0};
        Result status=native_status(hol_graph_store_call(w->native,HG_PHYSICAL_STATS,NULL,HGR_NONE,NULL,0,&reply));
        Atom *items[3];
        const char *names[]={"ASSUME","EQ_MP","TRANS"};
        for (size_t i=0;status==GOOD && i<3;++i) {
            Atom *triple[]={atom_symbol(a,names[i]),unsigned_number(a,reply.words[2*i]),
                            unsigned_number(a,reply.words[2*i+1])};
            if (!(items[i]=atom_expr(a,triple,3))) status=NO_MEMORY;
        }
        free(reply.words);
        return outcome(a,status,status==GOOD ? atom_expr(a,items,3) : NULL);
    }
    if (origin(v->sort) && (!strcmp(op,"new-type") || !strcmp(op,"new-const") ||
        !strcmp(op,"type-arity") || !strcmp(op,"const-type") || !strcmp(op,"define") ||
        !strcmp(op,"axiom") || !strcmp(op,"typedef"))) return declare(a,w,op,args,n);
    if (n == 2 && !strcmp(op,"view") && origin(v->sort)) {
        const char *name = word(args[1]);
        Sort mode = name && !strcmp(name,"dag") ? DAG : name && !strcmp(name,"flat") ? FLAT :
                    name && !strcmp(name,"frames") ? FRAME : SESSION;
        if (mode == SESSION) return refused(a,"expected dag, flat or frames");
        return outcome(a,GOOD,value(a,w,mode,0));
    }
    if (n == 1 && (((!strcmp(op,"stats") || !strcmp(op,"collect")) && origin(v->sort)) ||
                   ((!strcmp(op,"hyps") || !strcmp(op,"ports") || !strcmp(op,"support")) && v->sort == THEOREM) ||
                   ((!strcmp(op,"dest-eq") || !strcmp(op,"dest-lam") || !strcmp(op,"dest-app")) &&
                    v->sort == TERM))) return observe(a,v,op);

    uint32_t id = 0, args2[2];
    Sort kind = TERM;
    Result r = DECLINED;
    if (n == 3 && !strcmp(op,"infer") && origin(v->sort)) {
        const char *rule = word(args[1]);
        if (!rule) return outcome(a,DECLINED,NULL);
        Atom *reserved=value(a,w,THEOREM,0);
        if (!reserved) return outcome(a,NO_MEMORY,NULL);
        r=infer(w,v->sort,rule,args[2],&id);
        if (r==GOOD) r=attach(reserved,id);
        return outcome(a,r,reserved);
    } else if (n == 1 && !strcmp(op,"type-of") && v->sort == TERM) {
        r = command(w,HG_TYPEOF,NULL,&v->id,1,&id);
        kind = TYPE;
    } else if (origin(v->sort) && n == 3 && !strcmp(op,"aconv") &&
               typed(w,args[1],TERM,&args2[0]) && typed(w,args[2],TERM,&args2[1])) {
        Reply reply;
        r = request(w,HG_ACONV,NULL,HGR_NONE,args2,2,&reply);
        if (r == GOOD && (reply.count != 1 || reply.words[0] > 1)) { disconnect(w); r = DOWN; }
        Atom *yes = r == GOOD ? atom_bool(a,reply.words[0] != 0) : NULL;
        free(reply.words);
        return outcome(a,r,yes);
    } else if (n == 1 && !strcmp(op,"concl") && v->sort == THEOREM) {
        r = command(w,HG_CONCL,NULL,&v->id,1,&id);
    } else if (origin(v->sort) && ((!strcmp(op,"tyvar") && n == 2) ||
               (!strcmp(op,"type") && n == 3) || ((!strcmp(op,"const") || !strcmp(op,"var")) && n == 3))) {
        const char *name = word(args[1]);
        if (!name) return refused(a,"expected symbol name");
        char *wire = w->native ? NULL : hex_name(name);
        if (!w->native && !wire) return outcome(a,NO_MEMORY,NULL);
        const char *hex=w->native ? name : wire;
        if (!strcmp(op,"tyvar")) { kind = TYPE; r = command(w,HG_TYVAR,hex,NULL,0,&id); }
        else if (!strcmp(op,"type")) {
            kind = TYPE;
            if (args[2]->kind == ATOM_EXPR) {
                size_t len = args[2]->expr.len;
                uint32_t *ids = len && len <= SIZE_MAX / sizeof *ids ? malloc(len * sizeof *ids) : NULL;
                r = len && !ids ? NO_MEMORY : GOOD;
                for (size_t i=0; r == GOOD && i<len; ++i)
                    if (!typed(w,args[2]->expr.elems[i],TYPE,&ids[i])) r = DECLINED;
                if (r == GOOD) r = command(w,HG_TYPE,hex,ids,len,&id);
                free(ids);
            }
        } else if (typed(w,args[2],TYPE,args2))
            r = command(w,!strcmp(op,"const") ? HG_CONST : HG_VAR,hex,args2,1,&id);
        free(wire);
    } else if (origin(v->sort) && n == 3 && (!strcmp(op,"app") || !strcmp(op,"lam") || !strcmp(op,"eq")) &&
               typed(w,args[1],TERM,&args2[0]) && typed(w,args[2],TERM,&args2[1])) {
        r = command(w,!strcmp(op,"app") ? HG_APP : !strcmp(op,"lam") ? HG_LAM : HG_EQ,NULL,args2,2,&id);
    }
    return outcome(a,r,r == GOOD ? value(a,w,kind,id) : NULL);
}

Atom *cetta_hol_graph_dispatch(Arena *a, const char *op, Atom **args, uint32_t n) {
    if (!strcmp(op,"tcalc") && n == 1) {
        const char *policy = word(args[0]);
        if (!policy || (strcmp(policy,"sealed") && strcmp(policy,"standard") && strcmp(policy,"open")))
            return refused(a,"expected sealed, standard or open policy");
        GraphSession *w = calloc(1,sizeof *w);
        if (!w) return outcome(a,NO_MEMORY,NULL);
        pthread_mutexattr_t attr;
        if (pthread_mutexattr_init(&attr)) { free(w); return outcome(a,NO_MEMORY,NULL); }
        int lock_error = pthread_mutexattr_settype(&attr,PTHREAD_MUTEX_RECURSIVE);
        if (!lock_error) lock_error = pthread_mutex_init(&w->lock,&attr);
        pthread_mutexattr_destroy(&attr);
        if (lock_error) { free(w); return outcome(a,NO_MEMORY,NULL); }
        atomic_init(&w->refs,1);
        const char *transport=getenv("TCALC_HOL_TRANSPORT");
        if (transport && !strcmp(transport,"worker")) {
            const char *program=getenv("TCALC_HOL_BIN");
            if (!start(w,program && *program ? program : "hol_tcalc",policy)) {
                session_release(w); return error(a,"hol:error","cannot start Transform HOL live protocol v1");
            }
        } else if (!transport || !*transport || !strcmp(transport,"native")) {
            HolAxiomPolicy p=!strcmp(policy,"sealed") ? HOL_AXIOMS_SEALED :
                             !strcmp(policy,"standard") ? HOL_AXIOMS_STANDARD : HOL_AXIOMS_OPEN;
            w->native=hol_graph_store_new(p);
            if (!w->native) { session_release(w); return outcome(a,NO_MEMORY,NULL); }
            w->managed=true;
        } else {
            session_release(w); return refused(a,"unknown HOL graph transport");
        }
        Atom *s = value(a,w,SESSION,0);
        session_release(w);
        return outcome(a,GOOD,s);
    }
    Value *v = n ? get(args[0]) : NULL;
    if (!v) return refused(a,"expected a sealed Transform HOL graph value");
    pthread_mutex_lock(&v->worker->lock);
    Atom *result = call(a,op,v,args,n);
    pthread_mutex_unlock(&v->worker->lock);
    return result;
}

#define _GNU_SOURCE
#include "hol_tcalc_graph.h"
#include "seal.h"
#include "../kernel/proof_worker.h"

#include <inttypes.h>
#include <limits.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef enum { SESSION, DAG, FLAT, FRAME, TYPE, TERM, THEOREM } Sort;
typedef enum { GOOD, DECLINED, DOWN, NO_MEMORY } Result;
typedef struct {
    atomic_size_t refs;
    pthread_mutex_t lock;
    ProofWorker channel;
    bool managed;
} Worker;

typedef struct {
    atomic_size_t refs;
    Worker *worker;
    Sort sort;
    uint32_t id;
} Value;

typedef struct {
    uint64_t *words;
    size_t count;
    char rule[24];
} Reply;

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

static void worker_release(Worker *w) {
    if (atomic_fetch_sub(&w->refs, 1) != 1) return;
    proof_worker_close(&w->channel, false);
    pthread_mutex_destroy(&w->lock);
    free(w);
}

static Result command(Worker *,const char *,const char *,const uint32_t *,size_t,uint32_t *);
static void disconnect(Worker *w) { proof_worker_close(&w->channel, true); }

static void retain(void *p) {
    Value *v = p;
    if (atomic_fetch_add(&v->refs, 1) == SIZE_MAX) abort();
}

static void release(void *p) {
    Value *v = p;
    if (atomic_fetch_sub(&v->refs, 1) != 1) return;
    Worker *w = v->worker;
    if (v->id && w->managed) {
        pthread_mutex_lock(&w->lock);
        if (w->channel.input && command(w,"RELEASE",NULL,&v->id,1,NULL) != GOOD) disconnect(w);
        pthread_mutex_unlock(&w->lock);
    }
    worker_release(w);
    free(v);
}

static Atom *value(Arena *a, Worker *w, Sort sort, uint32_t id) {
    CettaSealObject *brand = cetta_seal_brand_get(&brand_cell, NULL);
    Value *v = brand ? malloc(sizeof *v) : NULL;
    if (!v) return NULL;
    /* A seal owns one retain, even when another seal designates the same
       numeric address. Copies of the seal share its native Value. */
    if (id && w->managed && command(w,"RETAIN",NULL,&id,1,NULL) != GOOD) {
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

static bool view(Sort kind) { return kind == DAG || kind == FLAT || kind == FRAME; }
static bool origin(Sort kind) { return kind == SESSION || view(kind); }

static bool start(Worker *w, const char *program, const char *policy) {
    char *argv[] = {(char *)program, "--live", "--policy", (char *)policy, NULL};
    if (!proof_worker_open(&w->channel,program,argv)) return false;
    if (proof_worker_exchange(&w->channel,"MANAGED\n",8)) {
        if (!strcmp(w->channel.line,"OK")) { w->managed=true; return true; }
        if (!strcmp(w->channel.line,"REFUSED")) return true; /* original v1 worker */
    }
    disconnect(w);
    return false;
}

static Result parse_reply(Worker *w, bool ports, Reply *out) {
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
static Result request(Worker *w, const char *verb, const char *name,
                      const uint32_t *args, size_t n, Reply *out) {
    *out = (Reply){0};
    if (!w->channel.input) return DOWN;
    char *text = NULL;
    size_t len = 0;
    FILE *mem = open_memstream(&text, &len);
    if (!mem) return NO_MEMORY;
    bool ok = fputs(verb, mem) != EOF && (!name || fprintf(mem, " %s", name) >= 0);
    for (size_t i = 0; ok && i < n; ++i) ok = fprintf(mem, " %" PRIu32, args[i]) >= 0;
    ok = ok && fputc('\n', mem) != EOF;
    if (fclose(mem) || !ok) { free(text); return NO_MEMORY; }
    ok = proof_worker_exchange(&w->channel,text,len);
    free(text);
    Result r = ok ? parse_reply(w, !strcmp(verb, "PORTS"), out) : DOWN;
    if (r == DOWN) disconnect(w);
    return r;
}

static Result command(Worker *w, const char *verb, const char *name,
                      const uint32_t *args, size_t n, uint32_t *id) {
    Reply reply;
    Result r = request(w, verb, name, args, n, &reply);
    if (r == GOOD && (reply.count != (size_t)(id != NULL) ||
                      (id && (!reply.words[0] || reply.words[0] > UINT32_MAX)))) {
        disconnect(w); r = DOWN;
    }
    if (r == GOOD && id) *id = (uint32_t)reply.words[0];
    free(reply.words);
    return r;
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
    if (r == DECLINED) return refused(a, "Transform refused this HOL operation");
    return error(a, "hol:error", r == DOWN ? "Transform HOL worker disconnected" : "graph handle allocation");
}

static bool typed(Worker *w, Atom *a, Sort kind, uint32_t *id) {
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
} Rule;
static const Rule rules[] = {
    {"REFL",1,TERM,TERM,false},{"ASSUME",1,TERM,TERM,false},{"BETA",1,TERM,TERM,false},
    {"TRANS",2,THEOREM,THEOREM,false},{"MK_COMB",2,THEOREM,THEOREM,false},
    {"EQ_MP",2,THEOREM,THEOREM,false},{"DEDUCT",2,THEOREM,THEOREM,false},
    {"ABS",2,TERM,THEOREM,false},{"INST",1,THEOREM,TERM,true},{"INST_TYPE",1,THEOREM,TYPE,true},
};

static const Rule *find_rule(const char *name) {
    for (size_t i = 0; i < sizeof rules/sizeof rules[0]; ++i)
        if (!strcmp(name, rules[i].name)) return &rules[i];
    return NULL;
}

static const Rule *find_cause(const char *name) {
    static const Rule declarations[] = {
        {"DEFINE",1,TERM,TERM,false},{"AXIOM",1,TERM,TERM,false},
        {"TYPEDEF_ABS",1,THEOREM,THEOREM,false},{"TYPEDEF_REP",1,THEOREM,THEOREM,false}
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

static Result infer(Worker *w, Sort mode, const char *rule, Atom *args, uint32_t *out) {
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
    if (r == GOOD && mode == DAG) {
        r = command(w,"DAG",rule,ids,n,out);
    } else if (r == GOOD && mode == FLAT) {
        for (size_t i = 0; r == GOOD && i < n; ++i) {
            const uint32_t pair[] = {(uint32_t)i, ids[i]};
            r = command(w,"FLAT SET",NULL,pair,2,NULL);
        }
        if (r == GOOD) {
            ids[0] = (uint32_t)n;
            for (size_t i = 0; i < n; ++i) ids[i+1] = (uint32_t)i;
            r = command(w,"FLAT",rule,ids,n+1,out);
        }
        /* These are scratch registers for one public inference. A successful
           result is pinned before the session lock is released. */
        if (w->managed && w->channel.input && command(w,"FLAT CLEAR",NULL,NULL,0,NULL) != GOOD) {
            disconnect(w); r=DOWN;
        }
    } else if (r == GOOD && mode == FRAME) {
        uint32_t count = (uint32_t)n;
        r = command(w,"FRAME BEGIN",rule,&count,1,NULL);
        if (r == GOOD) {
            for (size_t i = 0; r == GOOD && i < n; ++i) r = command(w,"FRAME CITE",NULL,&ids[i],1,NULL);
            if (r == GOOD) r = command(w,"FRAME RETURN",NULL,NULL,0,out);
            if (r != GOOD && w->channel.input) {
                Result cleanup = command(w,"FRAME CANCEL",NULL,NULL,0,NULL);
                if (cleanup != GOOD) { disconnect(w); r = DOWN; }
            }
        }
    }
    free(ids);
    return r;
}

static Atom *observe(Arena *a, Value *v, const char *op) {
    Worker *w = v->worker;
    bool collecting = !strcmp(op,"collect");
    bool stats = collecting || !strcmp(op,"stats");
    if (collecting && !w->managed) return refused(a,"worker does not support root collection");
    bool ports = !strcmp(op,"ports");
    bool support = !strcmp(op,"support");
    const char *verb = support ? "SUPPORT" : collecting ? "COLLECT" : stats ? "STATS" : ports ? "PORTS" : !strcmp(op,"hyps") ? "HYPS" :
                       !strcmp(op,"dest-eq") ? "DEST_EQ" : !strcmp(op,"dest-lam") ? "DEST_LAM" : "DEST_APP";
    bool two = !strncmp(verb,"DEST_",5);
    Reply reply;
    Result r = request(w,verb,NULL,stats ? NULL : &v->id,stats ? 0 : 1,&reply);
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
            if (x <= INT64_MAX) item = atom_int(a,(int64_t)x);
            else {
                char decimal[32];
                snprintf(decimal,sizeof decimal,"%" PRIu64,x);
                item = atom_bigint(a,decimal);
            }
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

static Atom *declare(Arena *a, Worker *w, const char *op, Atom **args, uint32_t n) {
    uint32_t operand = 0, id = 0;
    Result r = DECLINED;
    if (!strcmp(op,"define")) {
        if (n == 2 && typed(w,args[1],TERM,&operand)) r = command(w,"DEFINE",NULL,&operand,1,&id);
        return outcome(a,r,r == GOOD ? value(a,w,THEOREM,id) : NULL);
    }
    const char *name = n > 1 ? word(args[1]) : NULL;
    if (!name) return refused(a,"expected declaration name");
    char *hex = hex_name(name);
    if (!hex) return outcome(a,NO_MEMORY,NULL);
    Atom *out = NULL;
    if (!strcmp(op,"new-type") && n == 3 && args[2]->kind == ATOM_GROUNDED &&
        args[2]->ground.gkind == GV_INT && args[2]->ground.ival >= 0 && args[2]->ground.ival <= UINT32_MAX) {
        operand = (uint32_t)args[2]->ground.ival;
        r = command(w,"NEW_TYPE",hex,&operand,1,NULL);
        if (r == GOOD) out = atom_bool(a,true);
    } else if (!strcmp(op,"new-const") && n == 3 && typed(w,args[2],TYPE,&operand)) {
        r = command(w,"NEW_CONST",hex,&operand,1,NULL);
        if (r == GOOD) out = atom_bool(a,true);
    } else if (!strcmp(op,"type-arity") && n == 2) {
        Reply reply;
        r = request(w,"TYPE_ARITY",hex,NULL,0,&reply);
        if (r == GOOD && (reply.count != 1 || reply.words[0] > UINT32_MAX)) { disconnect(w); r = DOWN; }
        if (r == GOOD) out = atom_int(a,(int64_t)reply.words[0]);
        free(reply.words);
    } else if (!strcmp(op,"const-type") && n == 2) {
        r = command(w,"CONST_TYPE",hex,NULL,0,&id);
        if (r == GOOD) out = value(a,w,TYPE,id);
    } else if (!strcmp(op,"axiom") && n == 3 && typed(w,args[2],TERM,&operand)) {
        r = command(w,"AXIOM",hex,&operand,1,&id);
        if (r == GOOD) out = value(a,w,THEOREM,id);
    } else if (!strcmp(op,"typedef") && n == 5 && word(args[2]) && word(args[3]) && typed(w,args[4],THEOREM,&operand)) {
        char *abs = hex_name(word(args[2])), *rep = hex_name(word(args[3])), *names = NULL;
        r = NO_MEMORY;
        if (abs && rep && asprintf(&names,"%s %s %s",hex,abs,rep) >= 0) {
            Reply reply;
            r = request(w,"TYPEDEF",names,&operand,1,&reply);
            if (r == GOOD && (reply.count != 2 || !reply.words[0] || !reply.words[1] ||
                reply.words[0] > UINT32_MAX || reply.words[1] > UINT32_MAX)) { disconnect(w); r = DOWN; }
            if (r == GOOD) {
                Atom *pair[] = {value(a,w,THEOREM,(uint32_t)reply.words[0]),
                                value(a,w,THEOREM,(uint32_t)reply.words[1])};
                if (pair[0] && pair[1]) out = atom_expr(a,pair,2);
            }
            free(reply.words); free(names);
        }
        free(abs); free(rep);
    }
    free(hex);
    return outcome(a,r,out);
}

static Atom *call(Arena *a, const char *op, Value *v, Atom **args, uint32_t n) {
    Worker *w = v->worker;
    if (n == 1 && !strcmp(op,"id") && !origin(v->sort)) return atom_int(a,v->id);
    if (n == 2 && !strcmp(op,"same")) {
        Value *other = get(args[1]);
        return atom_bool(a,other && other->worker == w && other->sort == v->sort && other->id == v->id);
    }
    if (!w->channel.input) return outcome(a,DOWN,NULL);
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
    if (n == 3 && !strcmp(op,"infer") && view(v->sort)) {
        const char *rule = word(args[1]);
        if (rule) r = infer(w,v->sort,rule,args[2],&id);
        kind = THEOREM;
    } else if (n == 1 && !strcmp(op,"type-of") && v->sort == TERM) {
        r = command(w,"TYPEOF",NULL,&v->id,1,&id);
        kind = TYPE;
    } else if (origin(v->sort) && n == 3 && !strcmp(op,"aconv") &&
               typed(w,args[1],TERM,&args2[0]) && typed(w,args[2],TERM,&args2[1])) {
        Reply reply;
        r = request(w,"ACONV",NULL,args2,2,&reply);
        if (r == GOOD && (reply.count != 1 || reply.words[0] > 1)) { disconnect(w); r = DOWN; }
        Atom *yes = r == GOOD ? atom_bool(a,reply.words[0] != 0) : NULL;
        free(reply.words);
        return outcome(a,r,yes);
    } else if (n == 1 && !strcmp(op,"concl") && v->sort == THEOREM) {
        r = command(w,"CONCL",NULL,&v->id,1,&id);
    } else if (origin(v->sort) && ((!strcmp(op,"tyvar") && n == 2) ||
               (!strcmp(op,"type") && n == 3) || ((!strcmp(op,"const") || !strcmp(op,"var")) && n == 3))) {
        const char *name = word(args[1]);
        if (!name) return refused(a,"expected symbol name");
        char *hex = hex_name(name);
        if (!hex) return outcome(a,NO_MEMORY,NULL);
        if (!strcmp(op,"tyvar")) { kind = TYPE; r = command(w,"TYVAR",hex,NULL,0,&id); }
        else if (!strcmp(op,"type")) {
            kind = TYPE;
            if (args[2]->kind == ATOM_EXPR) {
                size_t len = args[2]->expr.len;
                uint32_t *ids = len && len <= SIZE_MAX / sizeof *ids ? malloc(len * sizeof *ids) : NULL;
                r = len && !ids ? NO_MEMORY : GOOD;
                for (size_t i=0; r == GOOD && i<len; ++i)
                    if (!typed(w,args[2]->expr.elems[i],TYPE,&ids[i])) r = DECLINED;
                if (r == GOOD) r = command(w,"TYPE",hex,ids,len,&id);
                free(ids);
            }
        } else if (typed(w,args[2],TYPE,args2))
            r = command(w,!strcmp(op,"const") ? "CONST" : "VAR",hex,args2,1,&id);
        free(hex);
    } else if (origin(v->sort) && n == 3 && (!strcmp(op,"app") || !strcmp(op,"lam") || !strcmp(op,"eq")) &&
               typed(w,args[1],TERM,&args2[0]) && typed(w,args[2],TERM,&args2[1])) {
        r = command(w,!strcmp(op,"app") ? "APP" : !strcmp(op,"lam") ? "LAM" : "EQ",NULL,args2,2,&id);
    }
    return outcome(a,r,r == GOOD ? value(a,w,kind,id) : NULL);
}

Atom *cetta_hol_graph_dispatch(Arena *a, const char *op, Atom **args, uint32_t n) {
    if (!strcmp(op,"tcalc") && n == 1) {
        const char *policy = word(args[0]);
        if (!policy || (strcmp(policy,"sealed") && strcmp(policy,"standard") && strcmp(policy,"open")))
            return refused(a,"expected sealed, standard or open policy");
        Worker *w = calloc(1,sizeof *w);
        if (!w) return outcome(a,NO_MEMORY,NULL);
        pthread_mutexattr_t attr;
        if (pthread_mutexattr_init(&attr)) { free(w); return outcome(a,NO_MEMORY,NULL); }
        int lock_error = pthread_mutexattr_settype(&attr,PTHREAD_MUTEX_RECURSIVE);
        if (!lock_error) lock_error = pthread_mutex_init(&w->lock,&attr);
        pthread_mutexattr_destroy(&attr);
        if (lock_error) { free(w); return outcome(a,NO_MEMORY,NULL); }
        atomic_init(&w->refs,1);
        const char *program = getenv("TCALC_HOL_BIN");
        if (!start(w,program && *program ? program : "hol_tcalc",policy)) {
            worker_release(w); return error(a,"hol:error","cannot start Transform HOL live protocol v1");
        }
        Atom *s = value(a,w,SESSION,0);
        worker_release(w);
        return outcome(a,GOOD,s);
    }
    Value *v = n ? get(args[0]) : NULL;
    if (!v) return refused(a,"expected a sealed Transform HOL graph value");
    pthread_mutex_lock(&v->worker->lock);
    Atom *result = call(a,op,v,args,n);
    pthread_mutex_unlock(&v->worker->lock);
    return result;
}

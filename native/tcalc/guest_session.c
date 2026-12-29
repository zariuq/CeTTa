#define _GNU_SOURCE
#include "guest_session.h"
#include "../megalodon/mg_live_guest.h"
#include "guest_manifest.h"
#include "../kernel/proof_worker.h"
#include "seal.h"
#include "tcalc_memory.h"

#include <inttypes.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>

typedef enum { HOTG, DEDUKTI } Guest;
typedef enum { ROOT, DAG, FLAT, FRAMES, TYPE, TERM, CONTEXT, PROOF, PROPOSAL, RULE_ID,
               NUMBER, NAME, TRUTH, PARENTS, RULE_NAME, SUPPORT, STATS, SHAPE, SCALAR, DECL_INFO, REWRITE_INFO, AUXILIARY, SYNTAX, HINT, RULE_LIST, NAMES, NO_VALUE } Kind;
typedef TcGuestAction Action;

typedef struct {
    const char *name;
    Action action;
    TcGuestOpcode code;
    Kind output;
    const char *inputs;
} Operation;

/* Types in the wire signatures: t term, y type, c context, p theorem or
   typing judgment, n unsigned integer, s name, r staged rewrite proposal.
   A trailing * repeats the last type zero or more times. */
static const Operation hotg_ops[] = {
    {"PROP",TCG_BUILD,TCG_PROP,TYPE,""}, {"SET",TCG_BUILD,TCG_SET,TYPE,""}, {"TVAR",TCG_BUILD,TCG_TVAR,TYPE,"n"},
    {"ARR",TCG_BUILD,TCG_ARR,TYPE,"yy"}, {"TPALL",TCG_BUILD,TCG_TPALL,TYPE,"y"}, {"DB",TCG_BUILD,TCG_DB,TERM,"n"}, {"PRIM",TCG_BUILD,TCG_PRIM,TERM,"n"},
    {"APP",TCG_BUILD,TCG_APP,TERM,"tt"}, {"LAM",TCG_BUILD,TCG_LAM,TERM,"yt"}, {"ALL",TCG_BUILD,TCG_ALL,TERM,"yt"},
    {"IMP",TCG_BUILD,TCG_IMP,TERM,"tt"}, {"TAP",TCG_BUILD,TCG_TAP,TERM,"ty"}, {"TLAM",TCG_BUILD,TCG_TLAM,TERM,"t"},
    {"TALL",TCG_BUILD,TCG_TALL,TERM,"t"}, {"EMPTY",TCG_BUILD,TCG_EMPTY,CONTEXT,""}, {"BIND",TCG_BUILD,TCG_BIND,CONTEXT,"cy"},
    {"ASSUME",TCG_BUILD,TCG_ASSUME,CONTEXT,"ct"}, {"TYPEBIND",TCG_BUILD,TCG_TYPEBIND,CONTEXT,"c"},
    {"HYP",TCG_INFER,TCG_HYP,PROOF,"cn"}, {"KNOWN",TCG_INFER,TCG_KNOWN,PROOF,"cp"}, {"PTMAP",TCG_INFER,TCG_PTMAP,PROOF,"cpt"},
    {"PPFAP",TCG_INFER,TCG_PPFAP,PROOF,"cpp"}, {"TLAM",TCG_INFER,TCG_TLAM,PROOF,"cyp"}, {"PLAM",TCG_INFER,TCG_PLAM,PROOF,"ctp"},
    {"PTPAP",TCG_INFER,TCG_PTPAP,PROOF,"cpy"}, {"TPLAM",TCG_INFER,TCG_TPLAM,PROOF,"cp"},
    {"PUBLISH",TCG_DECLARE,TCG_PUBLISH,PROOF,"stp"}, {"DEFINE",TCG_DECLARE,TCG_DEFINE,TERM,"st"},
    {"CHECK",TCG_INSPECT,TCG_CHECK,TRUTH,"pct"}, {"NAMED",TCG_INSPECT,TCG_NAMED,PROOF,"s"},
    {"NAME",TCG_INSPECT,TCG_NAME,TERM,"s"}, {"CONCL",TCG_INSPECT,TCG_CONCL,TERM,"p"}, {"CTX",TCG_INSPECT,TCG_CTX,CONTEXT,"p"},
    {"TYPEOF",TCG_INSPECT,TCG_TYPEOF,TYPE,"ct"}, {"NODE",TCG_INSPECT,TCG_NODE,SHAPE,"e"}, {"SYMBOL",TCG_INSPECT,TCG_SYMBOL,NAME,"p"},
    {"ARG",TCG_INSPECT,TCG_ARG,AUXILIARY,"p"}, {"SUPPORT",TCG_INSPECT,TCG_SUPPORT,SUPPORT,"p"}, {"STATS",TCG_INSPECT,TCG_STATS,STATS,""}, {"PARENTS",TCG_INSPECT,TCG_PARENTS,PARENTS,"p"}, {"RULE",TCG_INSPECT,TCG_RULE_NAME,RULE_NAME,"p"}
};

static const Operation dedukti_ops[] = {
    {"EMPTY",TCG_BUILD,TCG_EMPTY,CONTEXT,""}, {"TYPE",TCG_BUILD,TCG_TYPE_TERM,TERM,""}, {"KIND",TCG_BUILD,TCG_KIND,TERM,""},
    {"DB",TCG_BUILD,TCG_DB,TERM,"n"}, {"CONST",TCG_BUILD,TCG_CONST,TERM,"s"}, {"AP",TCG_BUILD,TCG_AP,TERM,"tt"},
    {"PI",TCG_BUILD,TCG_PI,TERM,"tt"}, {"LAM",TCG_BUILD,TCG_LAM,TERM,"tt"}, {"ULAM",TCG_BUILD,TCG_ULAM,TERM,"t"},
    {"EXTEND",TCG_BUILD,TCG_EXTEND,CONTEXT,"p"}, {"PVAR",TCG_BUILD,TCG_PVAR,TERM,"n"},
    {"INFER",TCG_INFER,TCG_INFER_TERM,PROOF,"ct"}, {"CHECK",TCG_INFER,TCG_CHECK,PROOF,"ctt"},
    {"APPLY",TCG_INFER,TCG_APPLY,PROOF,"pp"}, {"ABS",TCG_INFER,TCG_ABS,PROOF,"pp"},
    {"PRODUCT",TCG_INFER,TCG_PRODUCT,PROOF,"pp"}, {"CONV",TCG_INFER,TCG_CONV,PROOF,"pp"},
    {"DECLARE",TCG_DECLARE,TCG_DECL_CONSTANT,TERM,"sp"}, {"DEFINABLE",TCG_DECLARE,TCG_DEFINABLE,TERM,"sp"},
    {"DEFINE",TCG_DECLARE,TCG_DEFINE,TERM,"spp"}, {"THEOREM",TCG_DECLARE,TCG_THEOREM,TERM,"spp"},
    {"BUDGET",TCG_DECLARE,TCG_BUDGET,TRUTH,"n"}, {"STATS",TCG_INSPECT,TCG_STATS,STATS,""}, {"STAGE",TCG_DECLARE,TCG_STAGE,PROPOSAL,"ntth*"}, {"INSTALL",TCG_DECLARE,TCG_INSTALL,RULE_ID,"r"},
    {"NODE",TCG_INSPECT,TCG_NODE,SHAPE,"t"}, {"CTX_NODE",TCG_INSPECT,TCG_CTX_NODE,SHAPE,"c"}, {"REVISION",TCG_INSPECT,TCG_REVISION,SCALAR,"p?"},
    {"DECL",TCG_INSPECT,TCG_DECL,DECL_INFO,"t"}, {"RULE_INFO",TCG_INSPECT,TCG_RULE_INFO,REWRITE_INFO,"i"},
    {"TERM",TCG_INSPECT,TCG_TERM_OF,TERM,"p"}, {"TYPEOF",TCG_INSPECT,TCG_TYPEOF,TERM,"p"}, {"CONTEXT",TCG_INSPECT,TCG_CONTEXT_OF,CONTEXT,"p"},
    {"PARENTS",TCG_INSPECT,TCG_PARENTS,PARENTS,"p"}, {"RULE",TCG_INSPECT,TCG_RULE_NAME,RULE_NAME,"p"},
    {"GCONST",TCG_BUILD,TCG_GCONST,TERM,"ss"},
    {"MODULE_NAME",TCG_DECLARE,TCG_MODULE_NAME,TRUTH,"s"},
    {"REQUIRE",TCG_INSPECT,TCG_REQUIRE,TRUTH,"s"},
    {"WHNF",TCG_INSPECT,TCG_WHNF,TERM,"p"}, {"NF",TCG_INSPECT,TCG_NF,TERM,"p"},
    {"EQUAL",TCG_INSPECT,TCG_EQUAL,SCALAR,"pp"}, {"SYMBOL",TCG_INSPECT,TCG_SYMBOL,NAMES,"t"},
    {"INJECTIVE",TCG_DECLARE,TCG_INJECTIVE,TERM,"sp"}, {"PRIVATE",TCG_DECLARE,TCG_PRIVATE,TERM,"sp"},
    {"PRIVATE_INJECTIVE",TCG_DECLARE,TCG_PRIVATE_INJECTIVE,TERM,"sp"},
    {"INSTALL_GROUP",TCG_DECLARE,TCG_INSTALL_GROUP,RULE_LIST,"rr*"}
};

typedef struct {
    Kind kind;
    uint32_t id;
} Slot;

typedef struct {
    const Operation *operation;
    size_t count;
    Slot inputs[4]; /* largest fixed-arity inference in these two guest signatures */
} Frame;

typedef struct {
    atomic_size_t references;
    pthread_mutex_t lock;
    const TcGuestProvider *provider;
    void *owner;
    ProofWorker worker;
    Guest guest;
} Session;

typedef struct {
    atomic_size_t references;
    Session *session;
    Slot slot;
    Slot *registers;
    size_t register_count;
    Frame *stack;
    size_t depth;
    size_t stack_capacity;
} Value;

static CettaSealBrandCell brand_cell = CETTA_SEAL_BRAND_CELL_INIT("tcalc-guest");
static const char payload_kind;

static const char *word(Atom *a) {
    if (!a) return NULL;
    if (a->kind == ATOM_SYMBOL) return atom_name_cstr(a);
    if (a->kind == ATOM_GROUNDED && a->ground.gkind == GV_STRING &&
        !memchr(a->ground.sval,0,atom_string_len(a))) return a->ground.sval;
    return NULL;
}

static bool number(const Atom *a, uint32_t *id) {
    if (!a || a->kind != ATOM_GROUNDED || a->ground.gkind != GV_INT ||
        a->ground.ival < 0 || (uint64_t)a->ground.ival > UINT32_MAX) return false;
    *id = (uint32_t)a->ground.ival;
    return true;
}

static Atom *message(Arena *a, const char *tag, const char *reason) {
    Atom *fields[] = {atom_symbol(a,tag),atom_string(a,reason)};
    return atom_expr(a,fields,2);
}
static Atom *invalid_call(Arena *a, const char *reason) { return message(a,"tcalc:invalid",reason); }
static Atom *interrupted(Arena *a) { return message(a,"tcalc:interrupted","guest worker disconnected"); }
static Atom *resource(Arena *a) { return message(a,"tcalc:incomplete","allocation or guest resource limit"); }

static void session_drop(Session *s) {
    if (atomic_fetch_sub(&s->references,1) != 1) return;
    if (s->owner) s->provider->close(s->owner);
    if (!s->provider) proof_worker_close(&s->worker,false);
    pthread_mutex_destroy(&s->lock);
    free(s);
}

static void retain(void *p) {
    Value *v = p;
    if (atomic_fetch_add(&v->references,1) == SIZE_MAX) abort();
}

static void release(void *p) {
    Value *v = p;
    if (atomic_fetch_sub(&v->references,1) != 1) return;
    free(v->registers);
    free(v->stack);
    session_drop(v->session);
    free(v);
}

static Atom *box(Arena *a, Session *s, Slot slot) {
    CettaSealObject *brand = cetta_seal_brand_get(&brand_cell,NULL);
    Value *v = brand ? calloc(1,sizeof *v) : NULL;
    if (!v) return NULL;
    v->session = s;
    v->slot = slot;
    atomic_init(&v->references,1);
    if (atomic_fetch_add(&s->references,1) == SIZE_MAX) abort();
    CettaSealNativePayload payload = {&payload_kind,v,retain,release};
    CettaSealObject *capsule = NULL;
    Atom *out = NULL;
    if (cetta_seal_native(brand,&payload,&capsule) == CETTA_SEAL_OK) {
        out = cetta_seal_object_atom(a,capsule);
        cetta_seal_release(capsule);
    }
    release(v);
    return out;
}

static Value *get(Atom *a) {
    CettaSealObject *brand = cetta_seal_brand_get(&brand_cell,NULL);
    void *p = NULL;
    if (!a || !brand || cetta_seal_unseal_native(brand,cetta_seal_atom_object(a),
                                                  &payload_kind,&p) != CETTA_SEAL_OK) return NULL;
    return p;
}

static bool control(Kind k) { return k == ROOT || k == DAG || k == FLAT || k == FRAMES; }

static Session *new_session(Guest guest) {
    Session *s = calloc(1, sizeof *s);
    if (!s) return NULL;
    if (pthread_mutex_init(&s->lock, NULL)) {
        free(s);
        return NULL;
    }
    atomic_init(&s->references, 1);
    s->guest = guest;
    return s;
}

static Atom *opened(Arena *a, Session *s) {
    Atom *out = box(a, s, (Slot){ROOT, 0});
    session_drop(s);
    return out ? out : resource(a);
}

Atom *tcalc_guest_attach_mg(Arena *a, struct MgTheory *theory) {
    Session *s = new_session(HOTG);
    if (!s) return resource(a);
    s->provider = mg_live_guest_provider();
    TcGuestStatus status = mg_live_guest_open(theory, &s->owner);
    if (status == TCG_OK) return opened(a, s);
    session_drop(s);
    if (status == TCG_INCOMPLETE) return resource(a);
    if (status == TCG_REFUSED) return invalid_call(a, "Megalodon theory");
    return message(a, "tcalc:interrupted", "Megalodon provider did not open the theory");
}

Atom *tcalc_guest_cite_mg(Arena *a, Atom *origin, struct MgThm *theorem) {
    Value *v = get(origin);
    if (!v || !control(v->slot.kind) || v->session->provider != mg_live_guest_provider())
        return invalid_call(a, "expected a view of the receiving Megalodon theory");
    Session *s = v->session;
    pthread_mutex_lock(&s->lock);
    Atom *out = NULL;
    TcGuestStatus status = TCG_UNAVAILABLE;
    if (s->owner) {
        out = box(a, s, (Slot){PROOF, 0});
        status = out ? mg_live_guest_import(s->owner, theorem, &get(out)->slot.id) : TCG_INCOMPLETE;
    }
    pthread_mutex_unlock(&s->lock);
    if (status == TCG_OK) return out;
    if (status == TCG_INCOMPLETE) return resource(a);
    if (status == TCG_REFUSED) return invalid_call(a, "the theorem belongs to another Megalodon theory");
    return message(a, "tcalc:interrupted", "Megalodon session closed");
}

TcGuestStatus tcalc_guest_export_mg(Atom *proof, struct MgThm **theorem) {
    *theorem = NULL;
    Value *v = get(proof);
    if (!v || v->slot.kind != PROOF || v->session->provider != mg_live_guest_provider())
        return TCG_REFUSED;
    Session *s = v->session;
    pthread_mutex_lock(&s->lock);
    TcGuestStatus status = s->owner ? mg_live_guest_export(s->owner, v->slot.id, theorem) : TCG_UNAVAILABLE;
    pthread_mutex_unlock(&s->lock);
    return status;
}

static Atom *open_session(Arena *a, Guest guest) {
    const char *transport = getenv("TCALC_GUEST_TRANSPORT");
    bool legacy = transport && !strcmp(transport,"worker");
    if (transport && *transport && !legacy && strcmp(transport,"native"))
        return invalid_call(a,"unknown guest transport");
    Session *s = new_session(guest);
    if (!s) return resource(a);
    TcGuestStatus status = TCG_UNAVAILABLE;
    const char *profile = guest == HOTG ? "egal" : getenv("TCALC_DK_PROFILE");
    if (!profile || !*profile) profile = "lf";
    if (legacy) {
        const char *program = getenv(guest == HOTG ? "TCALC_MG_BIN" : "TCALC_DK_BIN");
        if (!program || !*program) program = guest == HOTG ? "mg_tcalc" : "dk_tcalc";
        char *mg[] = {(char *)program,"--profile","egal","--live",NULL};
        char *dk[] = {(char *)program,"--pts",!strncmp(profile,"cc",2) ? "cc" : "lf",
                      strstr(profile,"-eta") ? "--eta" : "--no-eta","--live",NULL};
        if (guest == DEDUKTI && strcmp(profile,"lf") && strcmp(profile,"lf-eta") &&
            strcmp(profile,"cc") && strcmp(profile,"cc-eta")) status=TCG_REFUSED;
        else if (proof_worker_open(&s->worker,program,guest == HOTG ? mg : dk)) status=TCG_OK;
    } else {
        s->provider = guest == HOTG ? tcg_mg_provider_v1() : tcg_dk_provider_v1();
        if (s->provider && s->provider->version == TC_GUEST_ABI_VERSION &&
            s->provider->size >= sizeof *s->provider && s->provider->open &&
            s->provider->call && s->provider->close) {
            status = tcalc_guest_open_native(s->provider,profile,&s->owner);
            if (status == TCG_OK && !s->owner) status=TCG_UNAVAILABLE;
        }
    }
    if (status != TCG_OK) {
        session_drop(s);
        if (status == TCG_INCOMPLETE) return resource(a);
        if (status == TCG_REFUSED) return invalid_call(a,"initial guest theory");
        return message(a,"tcalc:interrupted",guest == HOTG ? "cannot open Megalodon/HOTG" : "cannot open Dedukti");
    }
    return opened(a, s);
}

static const Operation *lookup(Guest guest, Action action, const char *name) {
    if (!name) return NULL;
    const Operation *ops = guest == HOTG ? hotg_ops : dedukti_ops;
    size_t n = guest == HOTG ? sizeof hotg_ops/sizeof *ops : sizeof dedukti_ops/sizeof *ops;
    for (size_t i = 0; i < n; ++i)
        if (ops[i].action == action && !strcmp(ops[i].name,name)) return ops+i;
    return NULL;
}

static bool arity(const Operation *op, size_t count) {
    size_t n = strlen(op->inputs);
    if (n >= 2 && op->inputs[n-1] == '*') return count >= n-2;
    if (n >= 2 && op->inputs[n-1] == '?') return count == n-1 || count == n-2;
    return count == n;
}

static Kind port(const Operation *op, size_t i) {
    size_t n = strlen(op->inputs);
    if (n >= 2 && op->inputs[n-1] == '*' && i >= n-2) i = n-2;
    if (i >= n) return NO_VALUE;
    switch (op->inputs[i]) {
    case 'h': return HINT;
    case 'e': return SYNTAX;
    case 'i': return RULE_ID;
    case 't': return TERM;
    case 'y': return TYPE;
    case 'c': return CONTEXT;
    case 'p': return PROOF;
    case 'r': return PROPOSAL;
    case 'n': return NUMBER;
    case 's': return NAME;
    default: return NO_VALUE;
    }
}

static Slot argument(Session *s, Atom *a) {
    Value *v = get(a);
    if (v && v->session == s && !control(v->slot.kind)) return v->slot;
    uint32_t n;
    if (number(a,&n)) return (Slot){NUMBER,n};
    return (Slot){NO_VALUE,0};
}

static bool parse_number(const char *text, uint64_t *out) {
    if (!text || !*text) return false;
    uint64_t n = 0;
    for (; *text; ++text) {
        unsigned digit = (unsigned char)*text - (unsigned)'0';
        if (digit > 9 || n > (UINT64_MAX - digit)/10) return false;
        n = n*10 + digit;
    }
    *out = n;
    return true;
}

static char *token(char **cursor) {
    if (!*cursor || !**cursor) return NULL;
    char *field = *cursor;
    char *end = strchr(field,' ');
    if (end) { *end = 0; *cursor = end+1; } else *cursor = NULL;
    return field;
}

static Atom *bad_reply(Arena *a, Session *s) {
    if (!s->provider) {
        proof_worker_close(&s->worker,true);
        return interrupted(a);
    }
    if (s->owner) s->provider->close(s->owner);
    s->owner = NULL;
    return message(a,"tcalc:interrupted","guest session closed");
}

static bool decode_name(char *text, TcGuestValue *v) {
    size_t n = strlen(text);
    if (!n || n % 2) return false;
    static const char digits[] = "0123456789abcdef";
    for (size_t i=0; i<n; i+=2) {
        const char *hi=strchr(digits,text[i]), *lo=strchr(digits,text[i+1]);
        if (!hi || !lo) return false;
        text[i/2] = (char)(16*(hi-digits) + (lo-digits));
    }
    v->text=text;
    v->length=n/2;
    return true;
}

static TcGuestSort value_sort(Kind kind) {
    switch (kind) {
    case TYPE: return TCG_TYPE;
    case TERM: return TCG_TERM;
    case CONTEXT: return TCG_CONTEXT;
    case PROOF: return TCG_PROOF;
    case PROPOSAL: return TCG_PROPOSAL;
    case RULE_ID: return TCG_RULE;
    case NAME: return TCG_TEXT;
    case RULE_NAME: return TCG_TAG;
    default: return TCG_NUMBER;
    }
}

static bool handle_kind(Kind k) { return k >= TYPE && k <= RULE_ID; }

typedef struct {
    const TcGuestValue *fields;
    size_t remaining;
    char *wire;
    bool invalid;
} ReplyReader;

static bool read_field(ReplyReader *r, Kind kind, TcGuestValue *v) {
    TcGuestSort sort = value_sort(kind);
    if (!r->remaining) return false;
    --r->remaining;
    if (r->fields) {
        *v = *r->fields++;
        if (v->sort != sort) return false;
    } else {
        char *field = token(&r->wire);
        if (!field) return false;
        *v = (TcGuestValue){.sort=sort};
        if (sort == TCG_TAG) {
            v->text=field;
            v->length=strlen(field);
        } else if (sort == TCG_TEXT) {
            if (!decode_name(field,v)) return false;
        } else if (!parse_number(field,&v->value)) return false;
    }
    if (handle_kind(kind)) return v->value && v->value <= UINT32_MAX;
    if (sort == TCG_TEXT || sort == TCG_TAG) {
        if (!v->text || !v->length || v->length > UINT32_MAX) return false;
        if (sort == TCG_TAG) {
            for (size_t i=0; i<v->length; ++i) {
                unsigned char c=(unsigned char)v->text[i];
                if (!(c>='A' && c<='Z') && !(c>='0' && c<='9') && c!='_') return false;
            }
        }
    }
    return true;
}

static Atom *read_atom(Arena *a, Session *s, ReplyReader *r, Kind kind) {
    TcGuestValue v;
    if (!read_field(r,kind,&v)) { r->invalid=true; return NULL; }
    if (handle_kind(kind)) return box(a,s,(Slot){kind,(uint32_t)v.value});
    if (kind == NAME) return atom_string_n(a,v.text,v.length);
    if (kind == RULE_NAME)
        return atom_symbol_id(a,symbol_intern_bytes(g_symbols,(const uint8_t *)v.text,(uint32_t)v.length));
    if (v.value <= INT64_MAX) return atom_int(a,(int64_t)v.value);
    char digits[32];
    snprintf(digits,sizeof digits,"%" PRIu64,v.value);
    return atom_bigint(a,digits);
}

static const char *shape_ports(Guest guest, const char *op, const char *tag) {
    if (!tag) return NULL;
    if (!strcmp(op,"CTX_NODE"))
        return !strcmp(tag,"EMPTY") ? "" : !strcmp(tag,"EXTEND") ? "ct" : NULL;
    if (!strcmp(op,"ARG"))
        return !strcmp(tag,"TERM") ? "t" : !strcmp(tag,"TYPE") ? "y" : !strcmp(tag,"NUMBER") ? "n" : NULL;
    if (!strcmp(tag,"DB")) return "n";
    if (guest == DEDUKTI) {
        if (!strcmp(tag,"TYPE") || !strcmp(tag,"KIND")) return "";
        if (!strcmp(tag,"PVAR")) return "n";
        if (!strcmp(tag,"CONST")) return "s";
        if (!strcmp(tag,"AP") || !strcmp(tag,"LAM") || !strcmp(tag,"PI")) return "tt";
        if (!strcmp(tag,"ULAM")) return "t";
    } else {
        if (!strcmp(tag,"PROP") || !strcmp(tag,"SET")) return "";
        if (!strcmp(tag,"TVAR") || !strcmp(tag,"PRIM")) return "n";
        if (!strcmp(tag,"NAME")) return "s";
        if (!strcmp(tag,"ARR")) return "yy";
        if (!strcmp(tag,"TPALL")) return "y";
        if (!strcmp(tag,"APP") || !strcmp(tag,"IMP")) return "tt";
        if (!strcmp(tag,"LAM") || !strcmp(tag,"ALL")) return "yt";
        if (!strcmp(tag,"TAP")) return "ty";
        if (!strcmp(tag,"TLAM") || !strcmp(tag,"TALL")) return "t";
    }
    return NULL;
}

static Atom *record_reply(Arena *a, Session *s, const Operation *op, ReplyReader *r) {
    Atom *fields[5];
    size_t count = 0;
    const char *ports = "nntt";
    if (op->output != REWRITE_INFO) {
        if (op->output == DECL_INFO) {
            fields[count] = read_atom(a,s,r,NAME);
            if (!fields[count++]) return r->invalid ? bad_reply(a,s) : resource(a);
        }
        Atom *tag = read_atom(a,s,r,RULE_NAME);
        if (!tag) return r->invalid ? bad_reply(a,s) : resource(a);
        fields[count++] = tag;
        const char *label = atom_name_cstr(tag);
        if (op->output != DECL_INFO) ports=shape_ports(s->guest,op->name,label);
        else if (!strcmp(label,"DEFINE")) ports="ntt";
        else if (!strcmp(label,"STATIC") || !strcmp(label,"DEFINABLE") ||
                 !strcmp(label,"INJECTIVE") || !strcmp(label,"THEOREM")) ports="nt";
        else ports=NULL;
    }
    if (!ports || strlen(ports)!=r->remaining) return bad_reply(a,s);
    for (; *ports; ++ports) {
        Kind k = *ports=='t' ? TERM : *ports=='y' ? TYPE : *ports=='c' ? CONTEXT :
                 *ports=='s' ? NAME : NUMBER;
        fields[count] = read_atom(a,s,r,k);
        if (!fields[count++]) return r->invalid ? bad_reply(a,s) : resource(a);
    }
    return atom_expr(a,fields,count);
}

/* Reserve the publicly reachable result before a publishing operation. A
   provider refusal leaves all reserved capsules private to this call. */
static Atom *reserve_handles(Arena *a, Session *s, Kind kind, size_t count) {
    if (kind != RULE_LIST) return box(a,s,(Slot){kind,0});
    Atom *list = atom_expr_builder_begin(a,count);
    if (!list) return NULL;
    for (size_t i=0; i<count; ++i) {
        list->expr.elems[i] = box(a,s,(Slot){RULE_ID,0});
        if (!list->expr.elems[i]) return NULL;
    }
    return atom_expr_builder_finish(a,list);
}

static Atom *decode_reply(Arena *a, Session *s, const Operation *op, ReplyReader *r, Atom *reserved) {
    Kind kind = op->output;
    if (reserved) {
        size_t n = kind == RULE_LIST ? reserved->expr.len : 1;
        if (r->remaining != n) return bad_reply(a,s);
        for (size_t i=0; i<n; ++i) {
            Value *v = get(kind == RULE_LIST ? reserved->expr.elems[i] : reserved);
            TcGuestValue result;
            if (!read_field(r,v->slot.kind,&result)) return bad_reply(a,s);
            v->slot.id=(uint32_t)result.value;
        }
        return reserved;
    }
    if (kind == TRUTH) return r->remaining ? bad_reply(a,s) : atom_bool(a,true);
    if (kind == SHAPE || kind == AUXILIARY || kind == DECL_INFO || kind == REWRITE_INFO)
        return record_reply(a,s,op,r);
    if (kind == NAME || kind == RULE_NAME || kind == SCALAR) {
        if (r->remaining!=1) return bad_reply(a,s);
        Atom *out = read_atom(a,s,r,kind);
        return out ? out : r->invalid ? bad_reply(a,s) : resource(a);
    }
    if (kind == STATS && r->remaining != (s->guest == HOTG ? 3u : 4u)) return bad_reply(a,s);
    if (kind == NAMES && r->remaining != 2) return bad_reply(a,s);
    Kind element = kind == STATS ? NUMBER : kind == NAMES ? NAME : PROOF;
    size_t count = r->remaining;
    Atom *list = atom_expr_builder_begin(a,count);
    if (!list) return resource(a);
    for (size_t i=0; i<count; ++i) {
        list->expr.elems[i] = read_atom(a,s,r,element);
        if (!list->expr.elems[i]) return r->invalid ? bad_reply(a,s) : resource(a);
    }
    return atom_expr_builder_finish(a,list);
}

static Atom *worker_call(Arena *a, Session *s, const Operation *op,
                         const TcGuestValue *inputs, size_t n, Atom *reserved) {
    char *text = NULL;
    size_t bytes = 0;
    FILE *stream = tc_text_open(&text,&bytes);
    if (!stream) return resource(a);
    bool ports = s->guest == HOTG && (op->output == RULE_NAME || op->output == PARENTS);
    const char *wire = ports ? "PORTS" : s->guest == HOTG && op->output == AUXILIARY ? "TYPED_ARG" : op->name;
    if (s->guest == HOTG && op->action == TCG_INFER) fputs("INFER ",stream);
    fputs(wire,stream);
    static const char digits[] = "0123456789abcdef";
    for (size_t i=0; i<n; ++i) {
        fputc(' ',stream);
        const TcGuestValue *v = &inputs[i];
        if (v->sort == TCG_TEXT) {
            for (size_t j=0; j<v->length; ++j) {
                unsigned char byte=(unsigned char)v->text[j];
                fputc(digits[byte>>4],stream);
                fputc(digits[byte&15],stream);
            }
        } else if (v->sort == TCG_TAG) fwrite(v->text,1,v->length,stream);
        else fprintf(stream,"%" PRIu64,v->value);
    }
    fputc('\n',stream);
    bool written = tc_text_close(stream);
    bool received = written && proof_worker_exchange(&s->worker,text,bytes);
    free(text);
    if (!written) return resource(a);
    if (!received) return interrupted(a);
    char *cursor=s->worker.line;
    char *status=token(&cursor);
    if (!status) return bad_reply(a,s);
    if (!strcmp(status,"REFUSED")) return invalid_call(a,op->name);
    if (!strcmp(status,"LIMIT")) return resource(a);
    if (strcmp(status,"OK")) return bad_reply(a,s);
    size_t count=cursor ? 1 : 0;
    if (cursor) for (const char *p=cursor; *p; ++p) if (*p==' ') ++count;
    ReplyReader reply={.wire=cursor,.remaining=count};
    if (ports) {
        /* The diagnostic PORTS verb returns both the rule and its parents. */
        Atom *tag=read_atom(a,s,&reply,RULE_NAME);
        if (!tag) return reply.invalid ? bad_reply(a,s) : resource(a);
        if (op->output == RULE_NAME) {
            TcGuestValue ignored;
            while (reply.remaining) if (!read_field(&reply,PROOF,&ignored)) return bad_reply(a,s);
            return tag;
        }
    }
    return decode_reply(a,s,op,&reply,reserved);
}

static bool prepare_inputs(Session *s, const Operation *op, Atom **atoms, const Slot *slots,
                           TcGuestValue *inputs, size_t n) {
    for (size_t i=0; i<n; ++i) {
        Kind k=port(op,i);
        if (k == NAME || k == HINT) {
            const char *text=atoms ? word(atoms[i]) : NULL;
            if (k == NAME || (text && !strcmp(text,"-"))) {
                if (!text || !*text) return false;
                inputs[i]=(TcGuestValue){.sort=k==NAME ? TCG_TEXT : TCG_TAG,
                                         .text=text,.length=strlen(text)};
                continue;
            }
            k=TERM;
        }
        Slot value=slots ? slots[i] : argument(s,atoms[i]);
        if (k == SYNTAX ? value.kind != TYPE && value.kind != TERM : value.kind != k) return false;
        inputs[i]=(TcGuestValue){.sort=value_sort(value.kind),.value=value.id};
    }
    return true;
}

/* All three views cross this boundary at a completed guest operation. */
static Atom *exchange(Arena *a, Session *s, const Operation *op, Atom **atoms,
                      const Slot *slots, size_t n) {
    if (!arity(op,n)) return invalid_call(a,"operand count");
    TcGuestValue local[4];
    TcGuestValue *inputs = n <= sizeof local/sizeof *local ? local : calloc(n,sizeof *inputs);
    if (!inputs) return resource(a);
    Atom *out = NULL;
    if (!prepare_inputs(s,op,atoms,slots,inputs,n)) out=invalid_call(a,"operand sort or session");
    Atom *reserved = NULL;
    if (!out && (handle_kind(op->output) || op->output == RULE_LIST)) {
        reserved=reserve_handles(a,s,op->output,n);
        if (!reserved) out=resource(a);
    }
    if (!out) {
        if (!s->provider) out=worker_call(a,s,op,inputs,n,reserved);
        else {
            TcGuestReply fields={0};
            TcGuestStatus status=s->provider->call(s->owner,op->action,op->code,inputs,n,&fields);
            if (status==TCG_OK && (fields.fields || !fields.count)) {
                ReplyReader r={.fields=fields.fields,.remaining=fields.count};
                out=decode_reply(a,s,op,&r,reserved);
            } else if (status==TCG_REFUSED) out=invalid_call(a,op->name);
            else if (status==TCG_INCOMPLETE) out=resource(a);
            else out=bad_reply(a,s);
        }
    }
    if (inputs != local) free(inputs);
    return out;
}

static Atom *indirect(Arena *a, Session *s, const Operation *op, const Slot *bank,
                      size_t size, const uint32_t *positions, size_t count) {
    Slot values[4];
    if (count > sizeof values/sizeof *values || !arity(op,count)) return invalid_call(a,"inference arity");
    for (size_t i=0; i<count; ++i) {
        if (positions[i] >= size) return invalid_call(a,"unbound input register");
        values[i] = bank[positions[i]];
    }
    return exchange(a,s,op,NULL,values,count);
}

static bool need_register(Value *v, uint32_t index) {
    if (index < v->register_count) return true;
    if (index != v->register_count || v->register_count >= SIZE_MAX / sizeof(Slot)) return false;
    Slot *r = realloc(v->registers,(v->register_count+1)*sizeof *r);
    if (!r) return false;
    v->registers = r;
    return true; /* the caller commits the new length when its write succeeds */
}

static Atom *flat_operation(Arena *a, Value *v, const char *verb, Atom **args, uint32_t n) {
    uint32_t reg;
    if (v->slot.kind != FLAT || n < 2 || !number(args[1],&reg)) return invalid_call(a,"expected flat view and register");
    if (!strcmp(verb,"reg_get") && n == 2) {
        if (reg >= v->register_count) return invalid_call(a,"unbound register");
        Slot value = v->registers[reg];
        if (value.kind == NUMBER) return atom_int(a,value.id);
        Atom *out = box(a,v->session,value);
        return out ? out : resource(a);
    }
    if (reg > v->register_count) return invalid_call(a,"allocate registers consecutively");
    if (!strcmp(verb,"reg_set") && n == 3) {
        Slot value = argument(v->session,args[2]);
        if (value.kind == NO_VALUE) return invalid_call(a,"expected local handle or unsigned index");
        if (!need_register(v,reg)) return resource(a);
        v->registers[reg] = value;
        if (reg == v->register_count) ++v->register_count;
        return atom_bool(a,true);
    }
    if (!strcmp(verb,"reg_infer") && n == 4 && args[3]->kind == ATOM_EXPR) {
        const Operation *op = lookup(v->session->guest,TCG_INFER,word(args[2]));
        uint32_t positions[4];
        size_t count = args[3]->expr.len;
        if (!op) return word(args[2]) ? NULL : invalid_call(a,"expected an inference name");
        if (count > sizeof positions/sizeof *positions || !arity(op,count)) return invalid_call(a,"flat inference or arity");
        for (size_t i=0; i<count; ++i)
            if (!number(args[3]->expr.elems[i],&positions[i])) return invalid_call(a,"expected register number");
        if (!need_register(v,reg)) return resource(a);
        Atom *out = indirect(a,v->session,op,v->registers,v->register_count,positions,count);
        Value *completed = get(out);
        if (completed) {
            v->registers[reg] = completed->slot;
            if (reg == v->register_count) ++v->register_count;
        }
        return out;
    }
    return invalid_call(a,"invalid register operation");
}

/* A nested call reserves its position in the parent's ordered argument list.
   On refusal, the explicit frame remains available for cancellation. */
static bool can_return(const Value *v) {
    if (v->depth < 2) return true;
    const Frame *parent = &v->stack[v->depth-2];
    return port(parent->operation,parent->count) == PROOF;
}

static bool push_frame(Value *v, const Operation *op) {
    if (v->depth == v->stack_capacity) {
        if (v->depth >= SIZE_MAX/(2*sizeof(Frame))) return false;
        size_t capacity = v->depth ? 2*v->depth : 4;
        Frame *frames = realloc(v->stack,capacity*sizeof *frames);
        if (!frames) return false;
        v->stack = frames;
        v->stack_capacity = capacity;
    }
    v->stack[v->depth++] = (Frame){.operation=op};
    return true;
}

static bool cite(Frame *f, Slot input) {
    if (f->count >= sizeof f->inputs/sizeof *f->inputs || input.kind == NO_VALUE ||
        port(f->operation,f->count) != input.kind) return false;
    f->inputs[f->count++] = input;
    return true;
}

static Atom *return_frame(Arena *a, Value *v) {
    if (!v->depth) return invalid_call(a,"no pending frame");
    Frame *f = &v->stack[v->depth-1];
    if (!can_return(v)) return invalid_call(a,"parent cannot accept this judgment");
    Atom *out = exchange(a,v->session,f->operation,NULL,f->inputs,f->count);
    Value *completed = get(out);
    if (completed) {
        --v->depth;
        if (v->depth) cite(&v->stack[v->depth-1],completed->slot);
    }
    return out;
}

static Atom *frame_operation(Arena *a, Value *v, const char *verb, Atom **args, uint32_t n) {
    if (v->slot.kind != FRAMES) return invalid_call(a,"expected frame view");
    if (!strcmp(verb,"begin") && n == 2) {
        const Operation *op = lookup(v->session->guest,TCG_INFER,word(args[1]));
        if (!op) return word(args[1]) ? NULL : invalid_call(a,"expected an inference name");
        if (v->depth && port(v->stack[v->depth-1].operation,v->stack[v->depth-1].count) != PROOF)
            return invalid_call(a,"parent expects another operand sort");
        return push_frame(v,op) ? atom_bool(a,true) : resource(a);
    }
    if (!v->depth) return invalid_call(a,"no pending frame");
    if (!strcmp(verb,"cite") && n == 2) {
        if (!cite(&v->stack[v->depth-1],argument(v->session,args[1]))) return invalid_call(a,"unexpected frame operand");
        return atom_bool(a,true);
    }
    if (!strcmp(verb,"return") && n == 1) return return_frame(a,v);
    if (!strcmp(verb,"cancel") && n == 1) { --v->depth; return atom_bool(a,true); }
    return invalid_call(a,"invalid frame operation");
}

static Atom *invoke(Arena *a, Value *v, const Operation *op, Atom *args) {
    size_t n = args->expr.len;
    if (!arity(op,n)) return invalid_call(a,"operand count");
    if (op->action != TCG_INFER || v->slot.kind == ROOT || v->slot.kind == DAG)
        return exchange(a,v->session,op,args->expr.elems,NULL,n);
    if (v->slot.kind == FLAT) {
        Slot bank[4];
        uint32_t positions[4];
        if (n > sizeof bank/sizeof *bank) return invalid_call(a,"inference arity");
        for (size_t i=0; i<n; ++i) {
            bank[i] = argument(v->session,args->expr.elems[i]);
            positions[i] = (uint32_t)i;
        }
        return indirect(a,v->session,op,bank,n,positions,n);
    }
    const size_t saved = v->depth;
    if (!push_frame(v,op)) return resource(a);
    for (size_t i=0; i<n; ++i) {
        if (!cite(&v->stack[saved],argument(v->session,args->expr.elems[i]))) {
            v->depth = saved;
            return invalid_call(a,"unexpected frame operand");
        }
    }
    Atom *out = return_frame(a,v);
    v->depth = saved;
    return out;
}

static Atom *call(Arena *a, Value *v, const char *verb, Atom **args, uint32_t n) {
    if (!strcmp(verb,"same") && n == 2) {
        Value *other = get(args[1]);
        return atom_bool(a,other && (v == other || (v->session == other->session &&
            !control(v->slot.kind) && v->slot.kind == other->slot.kind && v->slot.id == other->slot.id)));
    }
    if (!control(v->slot.kind)) return invalid_call(a,"expected a guest session or view");
    if (v->session->provider && !v->session->owner) return message(a,"tcalc:interrupted","guest session closed");
    if (!v->session->provider && !v->session->worker.input) return interrupted(a);
    if (!strcmp(verb,"view") && n == 2) {
        const char *style = word(args[1]);
        if (!style) return invalid_call(a,"expected dag, flat or frames");
        Kind kind;
        if (!strcmp(style,"dag")) kind=DAG;
        else if (!strcmp(style,"flat")) kind=FLAT;
        else if (!strcmp(style,"frames")) kind=FRAMES;
        else return invalid_call(a,"expected dag, flat or frames");
        Atom *out = box(a,v->session,(Slot){kind,0});
        return out ? out : resource(a);
    }
    if (!strncmp(verb,"reg_",4)) return flat_operation(a,v,verb,args,n);
    if (!strcmp(verb,"begin") || !strcmp(verb,"cite") || !strcmp(verb,"return") || !strcmp(verb,"cancel"))
        return frame_operation(a,v,verb,args,n);
    if (n != 3 || !args[2] || args[2]->kind != ATOM_EXPR) return invalid_call(a,"expected operation and operands");
    Action action;
    if (!strcmp(verb,"node")) action=TCG_BUILD;
    else if (!strcmp(verb,"infer")) action=TCG_INFER;
    else if (!strcmp(verb,"inspect")) action=TCG_INSPECT;
    else if (!strcmp(verb,"declare") && v->slot.kind == ROOT) action=TCG_DECLARE;
    else return invalid_call(a,"operation requires the owning session");
    const Operation *op = lookup(v->session->guest,action,word(args[1]));
    if (!op) return word(args[1]) ? NULL : invalid_call(a,"expected an operation name");
    return invoke(a,v,op,args[2]);
}

Atom *tcalc_guest_call(Arena *a, const char *verb, Atom **args, uint32_t n) {
    if (!strcmp(verb,"open") && n == 1) {
        const char *name = word(args[0]);
        if (name && !strcmp(name,"hotg")) return open_session(a,HOTG);
        if (name && !strcmp(name,"dedukti")) return open_session(a,DEDUKTI);
        return name ? NULL : invalid_call(a,"expected a guest name");
    }
    Value *v = n ? get(args[0]) : NULL;
    if (!v) return invalid_call(a,"expected a sealed Tcalc guest handle");
    pthread_mutex_lock(&v->session->lock);
    Atom *out = call(a,v,verb,args,n);
    pthread_mutex_unlock(&v->session->lock);
    return out;
}

#include "mg_live_guest.h"
#include "mg_worker.h"
#include <stdlib.h>
#include <string.h>

/* Addresses in the view name the resident store objects and retained native
   theorem occurrences. Distinct inferences can produce identical judgments. */
typedef struct {
    void *object;
    TcGuestSort sort;
    uint32_t known_parent;
} ViewEntry;

typedef struct {
    MgTheory *theory;
    ViewEntry *entries;
    size_t count, capacity;
    uint32_t *index, *known;
    size_t buckets, known_cap;
    TcGuestValue *fields;
    size_t length, field_cap;
    uint64_t issued;
} Live;

static bool reserve(void **array, size_t *capacity, size_t need, size_t width) {
    if (need <= *capacity) return true;
    size_t n=*capacity ? *capacity : 16;
    while (n<need) {
        if (n>SIZE_MAX/2) return false;
        n*=2;
    }
    if (n>SIZE_MAX/width) return false;
    void *p=realloc(*array,n*width);
    if (!p) return false;
    memset((char *)p+*capacity*width,0,(n-*capacity)*width);
    *array=p; *capacity=n;
    return true;
}

static size_t bucket(const void *p, size_t n) {
    uint64_t h=(uintptr_t)p;
    h=(h^(h>>33))*UINT64_C(0xff51afd7ed558ccd);
    return (size_t)(h^(h>>33))&(n-1);
}

static uint32_t address(Live *s, TcGuestSort sort, void *p) {
    if (!p) return 0;
    if (s->buckets) {
        for (size_t i=bucket(p,s->buckets);s->index[i];i=(i+1)&(s->buckets-1)) {
            uint32_t id=s->index[i];
            if (s->entries[id].object==p && s->entries[id].sort==sort) return id;
        }
    }
    if (s->count==UINT32_MAX || !reserve((void **)&s->entries,&s->capacity,s->count+2,sizeof *s->entries))
        return 0;
    if (s->count+1>=s->buckets/2) {
        if (s->buckets>SIZE_MAX/(2*sizeof *s->index)) return 0;
        size_t n=s->buckets ? s->buckets*2 : 32;
        uint32_t *idx=calloc(n,sizeof *idx);
        if (!idx) return 0;
        for (size_t id=1;id<=s->count;++id) {
            size_t i=bucket(s->entries[id].object,n);
            while (idx[i]) i=(i+1)&(n-1);
            idx[i]=(uint32_t)id;
        }
        free(s->index); s->index=idx; s->buckets=n;
    }
    size_t i=bucket(p,s->buckets);
    while (s->index[i]) i=(i+1)&(s->buckets-1);
    uint32_t id=(uint32_t)++s->count;
    if (sort==TCG_PROOF) mg_thm_retain(p);
    s->entries[id]=(ViewEntry){.sort=sort,.object=p};
    return s->index[i]=id;
}

static MgStatus field(Live *s,TcGuestSort sort,uint64_t value,const char *text,size_t len) {
    if (!reserve((void **)&s->fields,&s->field_cap,s->length+1,sizeof *s->fields)) return MG_NOMEM;
    s->fields[s->length++]=(TcGuestValue){.sort=sort,.value=value,.text=text,.length=len};
    return MG_OK;
}
static MgStatus tag(Live *s,const char *v) { return field(s,TCG_TAG,0,v,strlen(v)); }
static MgStatus number(Live *s,uint64_t v) { return field(s,TCG_NUMBER,v,NULL,0); }
static MgStatus object(Live *s,TcGuestSort sort,void *p) {
    uint32_t id=address(s,sort,p);
    return id ? field(s,sort,id,NULL,0) : MG_NOMEM;
}
static MgStatus text(Live *s,uint32_t name) {
    const MgName *n=mg_name_get(&s->theory->store,name);
    return n ? field(s,TCG_TEXT,0,n->text,n->len) : MG_REFUSED;
}
static TcGuestStatus result(MgStatus st) {
    if (st==MG_OK) return TCG_OK;
    return mg_status_undecided(st) || st==MG_UNFINISHED ? TCG_INCOMPLETE : TCG_REFUSED;
}

static MgStatus known(Live *s,uint32_t name,uint32_t *out) {
    const MgDecl *d=mg_env_lookup_quiet(mg_theory_snapshot(s->theory),name,MG_NS_KNOWN);
    if (!d) return MG_REFUSED;
    if (!reserve((void **)&s->known,&s->known_cap,(size_t)name+1,sizeof *s->known)) return MG_NOMEM;
    if (!s->known[name]) {
        MgThm *th=NULL;
        MgStatus st=mg_thm_from_known(s->theory,name,NULL,&th);
        if (st!=MG_OK) return st;
        s->known[name]=address(s,TCG_PROOF,th);
        mg_thm_release(th);
        if (!s->known[name]) return MG_NOMEM;
    }
    *out=s->known[name];
    return MG_OK;
}

typedef struct {
    MgFootprint seen, support;
} Support;

static MgStatus collect_support(MgCheck *check,Support *set,uint32_t name) {
    if (mg_footprint_has(&set->seen,name,MG_NS_KNOWN)) return MG_OK;
    if (!mg_footprint_add(&set->seen,name,MG_NS_KNOWN)) return MG_NOMEM;
    const MgDecl *d=mg_env_lookup_quiet(check->env,name,MG_NS_KNOWN);
    if (!d) return MG_REFUSED;
    if (d->kind==MG_DECL_AXIOM || (d->kind==MG_DECL_HOLE && d->filled_rev>check->env.rev))
        return mg_footprint_add(&set->support,name,MG_NS_KNOWN) ? MG_OK : MG_NOMEM;
    if (d->filled_rev<=check->env.rev) {
        MgKnownDeps ds={0};
        MgStatus st=mg_theory_known_meta(check->env.theory,name,NULL,&ds);
        for (uint32_t j=0;st==MG_OK && j<ds.axiom_count;++j)
            if (!mg_footprint_add(&set->support,ds.axioms[j],MG_NS_KNOWN)) st=MG_NOMEM;
        for (uint32_t j=0;st==MG_OK && j<ds.hole_count;++j)
            if (!mg_footprint_add(&set->support,ds.holes[j],MG_NS_KNOWN)) st=MG_NOMEM;
        mg_known_deps_free(&ds); return st;
    }
    if (d->kind!=MG_DECL_THEOREM || (!d->proof && !d->evidence)) return MG_UNFINISHED;
    if (check->depth>=check->depth_limit) return MG_CAPACITY;
    ++check->depth;
    MgStatus st=MG_OK;
    for (uint32_t i=0;st==MG_OK && i<d->deps.len;++i) {
        uint64_t key=d->deps.items[i];
        if ((key&1)==MG_NS_KNOWN) st=collect_support(check,set,(uint32_t)(key>>1));
    }
    --check->depth;
    return st;
}

static MgStatus support(Live *s,MgCheck *check,MgThm *th) {
    Support set={0};
    MgStatus st=MG_OK;
    for (uint32_t i=0;st==MG_OK && i<th->footprint.len;++i) {
        uint64_t key=th->footprint.items[i];
        if ((key&1)==MG_NS_KNOWN) st=collect_support(check,&set,(uint32_t)(key>>1));
    }
    for (uint32_t i=0;st==MG_OK && i<set.support.len;++i) {
        uint32_t id;
        st=known(s,(uint32_t)(set.support.items[i]>>1),&id);
        if (st==MG_OK) st=field(s,TCG_PROOF,id,NULL,0);
    }
    mg_footprint_free(&set.seen); mg_footprint_free(&set.support);
    return st;
}

static const char *const rule_names[]={
    [MG_RULE_HYP]="HYP",[MG_RULE_KNOWN]="KNOWN",[MG_RULE_TERM_APP]="PTMAP",
    [MG_RULE_PROOF_APP]="PPFAP",[MG_RULE_TERM_LAM]="TLAM",[MG_RULE_PROOF_LAM]="PLAM",
    [MG_RULE_TYPE_APP]="PTPAP",[MG_RULE_TYPE_LAM]="TPLAM"
};

static MgStatus observe_syntax(Live *s,TcGuestSort sort,void *x) {
    if (sort==TCG_TYPE) {
        MgTp *t=x;
        switch (t->tag) {
        case MG_TP_PROP: return tag(s,"PROP");
        case MG_TP_BASE:
            if (!t->n) return tag(s,"SET");
            if (tag(s,"BASE")!=MG_OK) return MG_NOMEM;
            return number(s,t->n);
        case MG_TP_VAR:
            if (tag(s,"TVAR")!=MG_OK) return MG_NOMEM;
            return number(s,t->n);
        case MG_TP_ALL:
            if (tag(s,"TPALL")!=MG_OK) return MG_NOMEM;
            return object(s,TCG_TYPE,t->a);
        case MG_TP_ARR:
            if (tag(s,"ARR")!=MG_OK || object(s,TCG_TYPE,t->a)!=MG_OK) return MG_NOMEM;
            return object(s,TCG_TYPE,t->b);
        }
        return MG_MALFORMED;
    }
    MgTm *t=x;
    static const char *const kinds[]={
        [MG_TM_DB]="DB",[MG_TM_PRIM]="PRIM",[MG_TM_NAME]="NAME",[MG_TM_AP]="APP",
        [MG_TM_LAM]="LAM",[MG_TM_ALL]="ALL",[MG_TM_IMP]="IMP",[MG_TM_TAP]="TAP",
        [MG_TM_TLAM]="TLAM",[MG_TM_TALL]="TALL"
    };
    if (t->tag>=sizeof kinds/sizeof *kinds || !kinds[t->tag]) return MG_MALFORMED;
    if (tag(s,kinds[t->tag])!=MG_OK) return MG_NOMEM;
    if (t->tag==MG_TM_NAME) return text(s,t->n);
    if (t->tag==MG_TM_DB || t->tag==MG_TM_PRIM) return number(s,t->n);
    if ((t->tag==MG_TM_LAM || t->tag==MG_TM_ALL) && object(s,TCG_TYPE,t->tp)!=MG_OK) return MG_NOMEM;
    if (object(s,TCG_TERM,t->f)!=MG_OK) return MG_NOMEM;
    if (t->tag==MG_TM_AP || t->tag==MG_TM_IMP) return object(s,TCG_TERM,t->x);
    if (t->tag==MG_TM_TAP) return object(s,TCG_TYPE,t->tp);
    return MG_OK;
}

typedef struct {
    TcGuestAction action;
    TcGuestOpcode op;
    const char *signature;
} Operation;
static const Operation operations[]={
    {TCG_BUILD,TCG_EMPTY,""},{TCG_BUILD,TCG_PROP,""},{TCG_BUILD,TCG_SET,""},
    {TCG_BUILD,TCG_TVAR,"n"},{TCG_BUILD,TCG_DB,"n"},{TCG_BUILD,TCG_PRIM,"n"},
    {TCG_BUILD,TCG_ARR,"yy"},{TCG_BUILD,TCG_TPALL,"y"},
    {TCG_BUILD,TCG_IMP,"tt"},{TCG_BUILD,TCG_APP,"tt"},
    {TCG_BUILD,TCG_ALL,"yt"},{TCG_BUILD,TCG_LAM,"yt"},{TCG_BUILD,TCG_TAP,"ty"},
    {TCG_BUILD,TCG_TLAM,"t"},{TCG_BUILD,TCG_TALL,"t"},
    {TCG_BUILD,TCG_BIND,"cy"},{TCG_BUILD,TCG_ASSUME,"ct"},{TCG_BUILD,TCG_TYPEBIND,"c"},
    {TCG_INFER,TCG_HYP,"cn"},{TCG_INFER,TCG_KNOWN,"cp"},
    {TCG_INFER,TCG_PTMAP,"cpt"},{TCG_INFER,TCG_PPFAP,"cpp"},{TCG_INFER,TCG_PTPAP,"cpy"},
    {TCG_INFER,TCG_PLAM,"ctp"},{TCG_INFER,TCG_TLAM,"cyp"},{TCG_INFER,TCG_TPLAM,"cp"},
    {TCG_INSPECT,TCG_TYPEOF,"ct"},{TCG_INSPECT,TCG_CHECK,"pct"},
    {TCG_INSPECT,TCG_CONCL,"p"},{TCG_INSPECT,TCG_CTX,"p"},{TCG_INSPECT,TCG_NODE,"e"},
    {TCG_INSPECT,TCG_NAMED,"s"},{TCG_INSPECT,TCG_NAME,"s"},{TCG_INSPECT,TCG_RULE_NAME,"p"},
    {TCG_INSPECT,TCG_PARENTS,"p"},{TCG_INSPECT,TCG_SUPPORT,"p"},{TCG_INSPECT,TCG_ARG,"p"},
    {TCG_INSPECT,TCG_SYMBOL,"p"},{TCG_INSPECT,TCG_STATS,""}
};

static MgStatus issue(Live *s,MgCheck *c,TcGuestOpcode op,void **v,const TcGuestValue *args) {
    MgCtx *ctx=v[0];
    MgWitness w={0};
    MgThm *parents[2]={NULL,NULL},*out=NULL;
    uint32_t count=0, cited=0;
    switch (op) {
    case TCG_HYP: w.rule=MG_RULE_HYP; w.index=(uint32_t)args[1].value; break;
    case TCG_KNOWN: {
        MgThm *th=v[1];
        if (th->origin!=MG_THM_DECLARATION || !th->decl ||
            th->decl!=mg_env_lookup_quiet(c->env,th->decl->name,MG_NS_KNOWN)) return MG_REFUSED;
        w.rule=MG_RULE_KNOWN; w.name=th->decl->name; cited=(uint32_t)args[1].value;
        break;
    }
    case TCG_PTMAP: w.rule=MG_RULE_TERM_APP; w.arg=v[2]; parents[count++]=v[1]; break;
    case TCG_PPFAP: w.rule=MG_RULE_PROOF_APP; parents[count++]=v[1]; parents[count++]=v[2]; break;
    case TCG_PTPAP: w.rule=MG_RULE_TYPE_APP; w.type=v[2]; parents[count++]=v[1]; break;
    case TCG_PLAM: w.rule=MG_RULE_PROOF_LAM; w.source=v[1]; parents[count++]=v[2]; break;
    case TCG_TLAM: w.rule=MG_RULE_TERM_LAM; w.type=v[1]; parents[count++]=v[2]; break;
    case TCG_TPLAM: w.rule=MG_RULE_TYPE_LAM; parents[count++]=v[1]; break;
    default: return MG_MALFORMED;
    }
    MgStatus st=mg_thm_step_at(s->theory,&w,ctx,parents,count,c->budget,NULL,&out);
    if (st!=MG_OK) return st;
    if (out->judgment.ctx!=ctx) st=MG_REFUSED;
    else {
        uint32_t id=address(s,TCG_PROOF,out);
        if (!id) st=MG_NOMEM;
        else {
            s->entries[id].known_parent=cited;
            st=field(s,TCG_PROOF,id,NULL,0);
            if (st==MG_OK) ++s->issued;
        }
    }
    mg_thm_release(out);
    return st;
}

static MgStatus observation(Live *s,MgCheck *c,TcGuestOpcode op,uint32_t id,MgThm *th) {
    MgWitness w=th->witness;
    switch (op) {
    case TCG_CONCL: return object(s,TCG_TERM,th->judgment.prop);
    case TCG_CTX: return object(s,TCG_CONTEXT,th->judgment.ctx);
    case TCG_SUPPORT: return support(s,c,th);
    case TCG_RULE_NAME:
        if (th->origin==MG_THM_STEP) return tag(s,rule_names[w.rule]);
        if (th->origin==MG_THM_DECLARATION && th->decl) {
            return tag(s,th->decl->kind==MG_DECL_AXIOM ? "GRANT" :
                         th->decl->kind==MG_DECL_HOLE ? "HOLE" : "DECLARATION");
        }
        return tag(s,th->origin==MG_THM_TREE ? "TREE" : "SESSION");
    case TCG_PARENTS:
        if (th->origin==MG_THM_DECLARATION) return MG_OK;
        if (th->origin!=MG_THM_STEP) return MG_UNFINISHED;
        if (w.rule==MG_RULE_KNOWN) {
            uint32_t parent=s->entries[id].known_parent;
            MgStatus st=parent ? MG_OK : known(s,w.name,&parent);
            return st==MG_OK ? field(s,TCG_PROOF,parent,NULL,0) : st;
        }
        for (unsigned j=0;j<th->premise_count;++j)
            if (object(s,TCG_PROOF,th->premises[j])!=MG_OK) return MG_NOMEM;
        return MG_OK;
    case TCG_SYMBOL:
        if (th->origin==MG_THM_DECLARATION && th->decl) return text(s,th->decl->name);
        return th->origin==MG_THM_STEP && w.rule==MG_RULE_KNOWN ? text(s,w.name) : MG_REFUSED;
    case TCG_ARG:
        if (th->origin!=MG_THM_STEP) return MG_REFUSED;
        if (w.rule==MG_RULE_HYP) return tag(s,"NUMBER")==MG_OK ? number(s,w.index) : MG_NOMEM;
        if (w.rule==MG_RULE_PROOF_LAM || w.rule==MG_RULE_TERM_APP)
            return tag(s,"TERM")==MG_OK ? object(s,TCG_TERM,w.rule==MG_RULE_PROOF_LAM ? w.source : w.arg) : MG_NOMEM;
        if (w.rule==MG_RULE_TERM_LAM || w.rule==MG_RULE_TYPE_APP)
            return tag(s,"TYPE")==MG_OK ? object(s,TCG_TYPE,w.type) : MG_NOMEM;
        return MG_REFUSED;
    default: return MG_MALFORMED;
    }
}

typedef struct {
    Live *s;
    const Operation *operation;
    const TcGuestValue *args;
    size_t count;
    MgStatus status;
} Request;

static MgStatus check_failed(const MgCheck *c) { return c->status==MG_OK ? MG_REFUSED : c->status; }

static MgStatus perform(Request *r,MgCheck *c) {
    Live *s=r->s;
    MgStore *st=&s->theory->store;
    const TcGuestValue *args=r->args;
    void *v[3]={NULL,NULL,NULL};
    const Operation *op=r->operation;
    for (size_t i=0;i<r->count;++i) {
        char k=op->signature[i];
        TcGuestValue a=args[i];
        if (k=='n') {
            if (a.sort!=TCG_NUMBER) return MG_MALFORMED;
            if (a.value>UINT32_MAX)
                return op->op==TCG_PRIM || op->op==TCG_HYP ? MG_REFUSED : MG_CAPACITY;
        } else if (k=='s') {
            if (a.sort!=TCG_TEXT || !a.text || !a.length || a.length>=UINT32_MAX ||
                memchr(a.text,0,a.length)) return MG_MALFORMED;
        } else {
            if (!a.value || a.value>s->count) return MG_MALFORMED;
            ViewEntry entry=s->entries[a.value];
            if (entry.sort!=a.sort ||
                (k=='e' ? (a.sort!=TCG_TERM && a.sort!=TCG_TYPE) :
                 k=='c' ? a.sort!=TCG_CONTEXT : k=='p' ? a.sort!=TCG_PROOF :
                 k=='y' ? a.sort!=TCG_TYPE : a.sort!=TCG_TERM)) return MG_MALFORMED;
            v[i]=entry.object;
            if (k=='p' && !mg_thm_valid_in(v[i],c->env)) return MG_REFUSED;
        }
    }
    if (op->action==TCG_INFER) return issue(s,c,op->op,v,args);
    uint32_t n=r->count ? (uint32_t)args[0].value : 0;
    MgCtx *ctx=v[0];
    switch (op->op) {
    case TCG_EMPTY: return object(s,TCG_CONTEXT,st->ctx_empty);
    case TCG_SET: return object(s,TCG_TYPE,mg_tp_base(st,0));
    case TCG_PROP: return object(s,TCG_TYPE,mg_tp_prop(st));
    case TCG_TVAR: return n==UINT32_MAX ? MG_CAPACITY : object(s,TCG_TYPE,mg_tp_var(st,n));
    case TCG_DB: return n==UINT32_MAX ? MG_CAPACITY : object(s,TCG_TERM,mg_tm_db(st,n));
    case TCG_PRIM:
        return n<s->theory->prim_len && s->theory->prims[n] ? object(s,TCG_TERM,mg_tm_prim(st,n)) : MG_REFUSED;
    case TCG_ARR: return object(s,TCG_TYPE,mg_tp_arr(st,v[0],v[1]));
    case TCG_TPALL: return object(s,TCG_TYPE,mg_tp_all(st,v[0]));
    case TCG_APP: return object(s,TCG_TERM,mg_tm_ap(st,v[0],v[1]));
    case TCG_IMP: return object(s,TCG_TERM,mg_tm_imp(st,v[0],v[1]));
    case TCG_ALL: return object(s,TCG_TERM,mg_tm_all(st,v[0],v[1]));
    case TCG_LAM: return object(s,TCG_TERM,mg_tm_lam(st,v[0],v[1]));
    case TCG_TLAM: return object(s,TCG_TERM,mg_tm_tlam(st,v[0]));
    case TCG_TALL: return object(s,TCG_TERM,mg_tm_tall(st,v[0]));
    case TCG_TAP: return object(s,TCG_TERM,mg_tm_tap(st,v[0],v[1]));
    case TCG_TYPEOF: {
        if (!mg_ctx_formed(c,ctx)) return check_failed(c);
        MgTp *tp=mg_infer(c,ctx->depth,ctx->terms,v[1]);
        return tp ? object(s,TCG_TYPE,tp) : check_failed(c);
    }
    case TCG_TYPEBIND:
        if (ctx->terms || ctx->hyps) return MG_REFUSED;
        if (ctx->depth==UINT32_MAX) return MG_CAPACITY;
        return object(s,TCG_CONTEXT,mg_ctx(st,ctx->depth+1,NULL,NULL));
    case TCG_BIND: case TCG_ASSUME: {
        if (!mg_ctx_formed(c,ctx)) return check_failed(c);
        MgTpList *terms=ctx->terms;
        MgTmList *hyps=ctx->hyps;
        if (op->op==TCG_BIND) {
            if (!mg_tp_plain_wf(v[1],ctx->depth)) return MG_REFUSED;
            terms=mg_tplist_cons(st,v[1],terms);
            if (!terms) return MG_NOMEM;
            if (hyps && !(hyps=mg_tmlist_shift1(c,hyps))) return check_failed(c);
        } else {
            MgTm *p=v[1];
            if (!mg_prop_formed(c,ctx->depth,terms,p)) return check_failed(c);
            if (s->theory->reference_conversion && !(p=mg_tm_normalize(c,p))) return check_failed(c);
            hyps=mg_tmlist_cons(st,p,hyps);
            if (!hyps) return MG_NOMEM;
        }
        MgCtx *inner=mg_ctx(st,ctx->depth,terms,hyps);
        if (!inner) return MG_NOMEM;
        return mg_ctx_formed(c,inner) ? object(s,TCG_CONTEXT,inner) : check_failed(c);
    }
    case TCG_CHECK: {
        MgThm *th=v[0]; ctx=v[1];
        if (!mg_ctx_formed(c,ctx) || !mg_prop_formed(c,ctx->depth,ctx->terms,v[2])) return check_failed(c);
        bool same=false;
        MgStatus status=mg_ctx_conv(c,th->judgment.ctx,ctx,&same);
        if (status!=MG_OK || !same) return status!=MG_OK ? status : MG_REFUSED;
        status=mg_conv(c,th->judgment.prop,v[2],&same);
        return status!=MG_OK ? status : same ? MG_OK : MG_REFUSED;
    }
    case TCG_NAME: case TCG_NAMED: {
        uint32_t name=mg_name_intern(st,args[0].text,args[0].length);
        if (!name) return MG_NOMEM;
        if (op->op==TCG_NAME)
            return mg_env_lookup_quiet(c->env,name,MG_NS_TERM) ? object(s,TCG_TERM,mg_tm_name(st,name)) : MG_REFUSED;
        uint32_t id;
        MgStatus status=known(s,name,&id);
        return status!=MG_OK ? status : field(s,TCG_PROOF,id,NULL,0);
    }
    case TCG_NODE: return observe_syntax(s,args[0].sort,v[0]);
    case TCG_STATS:
        if (number(s,s->issued)!=MG_OK || number(s,s->count)!=MG_OK) return MG_NOMEM;
        /* This provider wraps native LCF steps. It records no physical Transform firings. */
        return number(s,0);
    default: return observation(s,c,op->op,n,v[0]);
    }
}

/* Only operations that can descend into guest syntax or declaration
   dependencies require the native kernel's big-stack worker. */
static bool deep_operation(const Operation *op) {
    if (op->action==TCG_INFER) return true;
    switch (op->op) {
    case TCG_TYPEOF: case TCG_BIND: case TCG_ASSUME: case TCG_CHECK:
    case TCG_SUPPORT: case TCG_NAMED: case TCG_PARENTS: return true;
    default: return false;
    }
}

static void on_worker(MgDeepCall *call) {
    Request *r=call->context;
    MgBudget b;
    mg_budget_init(&b,0);
    b.interrupted=mg_deep_call_interrupted; b.interrupt_context=call;
    MgCheck c;
    mg_check_init(&c,mg_theory_snapshot(r->s->theory),&b,NULL);
    r->status=perform(r,&c);
}

static TcGuestStatus dispatch(void *owner,TcGuestAction action,TcGuestOpcode code,
                              const TcGuestValue *v,size_t n,TcGuestReply *reply) {
    if (!reply) return TCG_REFUSED;
    *reply=(TcGuestReply){0};
    Live *s=owner;
    if (!s) return TCG_UNAVAILABLE;
    const Operation *op=NULL;
    for (size_t j=0;j<sizeof operations/sizeof *operations;++j)
        if (operations[j].op==code && operations[j].action==action) { op=&operations[j]; break; }
    if (!op || strlen(op->signature)!=n || (n && !v)) return TCG_REFUSED;
    pthread_mutex_lock(&s->theory->lock);
    Request request={s,op,v,n,MG_DENIED};
    s->length=0;
    if (!s->theory->closed) {
        if (!reserve((void **)&s->fields,&s->field_cap,4,sizeof *s->fields))
            request.status=MG_NOMEM;
        else if (deep_operation(op)) {
            MgDeepCall job={.run=on_worker,.context=&request};
            atomic_init(&job.interrupt,false);
            if (!mg_deep_call(&job,NULL,NULL)) request.status=MG_CAPACITY;
        } else {
            MgCheck c;
            MgBudget b;
            mg_budget_init(&b,0);
            mg_check_init(&c,mg_theory_snapshot(s->theory),&b,NULL);
            request.status=perform(&request,&c);
        }
    }
    if (request.status==MG_OK) *reply=(TcGuestReply){s->fields,s->length};
    pthread_mutex_unlock(&s->theory->lock);
    return result(request.status);
}

TcGuestStatus mg_live_guest_open(MgTheory *theory,void **owner) {
    if (!owner) return TCG_REFUSED;
    *owner=NULL;
    if (!theory) return TCG_REFUSED;
    pthread_mutex_lock(&theory->lock);
    Live *s=NULL;
    TcGuestStatus status=TCG_REFUSED;
    if (!theory->closed) {
        s=calloc(1,sizeof *s);
        if (s) { mg_theory_retain(theory); s->theory=theory; status=TCG_OK; }
        else status=TCG_INCOMPLETE;
    }
    pthread_mutex_unlock(&theory->lock);
    *owner=s;
    return status;
}

TcGuestStatus mg_live_guest_import(void *owner,MgThm *th,uint32_t *id) {
    if (!id) return TCG_REFUSED;
    *id=0;
    Live *s=owner;
    if (!s || !th || th->theory!=s->theory) return TCG_REFUSED;
    pthread_mutex_lock(&s->theory->lock);
    bool valid=!s->theory->closed && mg_thm_valid_in(th,mg_theory_snapshot(s->theory));
    if (valid && th->origin==MG_THM_DECLARATION && th->decl) {
        uint32_t name=th->decl->name;
        if (reserve((void **)&s->known,&s->known_cap,(size_t)name+1,sizeof *s->known)) {
            *id=address(s,TCG_PROOF,th);
            if (*id && !s->known[name]) s->known[name]=*id;
        }
    } else if (valid) *id=address(s,TCG_PROOF,th);
    pthread_mutex_unlock(&s->theory->lock);
    return !valid ? TCG_REFUSED : *id ? TCG_OK : TCG_INCOMPLETE;
}

TcGuestStatus mg_live_guest_export(void *owner,uint32_t id,MgThm **th) {
    if (!th) return TCG_REFUSED;
    *th=NULL;
    Live *s=owner;
    if (!s || !id || id>s->count || s->entries[id].sort!=TCG_PROOF) return TCG_REFUSED;
    pthread_mutex_lock(&s->theory->lock);
    MgThm *candidate=s->entries[id].object;
    if (!s->theory->closed && mg_thm_valid_in(candidate,mg_theory_snapshot(s->theory))) {
        mg_thm_retain(candidate);
        *th=candidate;
    }
    pthread_mutex_unlock(&s->theory->lock);
    return *th ? TCG_OK : TCG_REFUSED;
}

static TcGuestStatus needs_theory(const TcGuestOptions *options,void **owner) {
    (void)options;
    if (owner) *owner=NULL;
    return TCG_UNAVAILABLE;
}
static void close_guest(void *owner) {
    Live *s=owner;
    if (!s) return;
    pthread_mutex_lock(&s->theory->lock);
    for (size_t i=s->count;i;i--)
        if (s->entries[i].sort==TCG_PROOF) mg_thm_release(s->entries[i].object);
    pthread_mutex_unlock(&s->theory->lock);
    mg_theory_release(s->theory);
    free(s->entries); free(s->known); free(s->index); free(s->fields); free(s);
}

const TcGuestProvider *mg_live_guest_provider(void) {
    static const TcGuestProvider provider={
        TC_GUEST_ABI_VERSION,sizeof(TcGuestProvider),needs_theory,dispatch,close_guest
    };
    return &provider;
}

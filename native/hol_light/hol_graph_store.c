/* Addressed observations over a single live HOLLightKernel.module instance.
   Syntax addresses identify interned objects. Each inference allocates an
   occurrence, even when two calls produce the same interned theorem. */
#include "hol_graph_store.h"
#include "hol_compiled_kernel.h"
#include "hol_physical.h"
#include "u64_index.h"
#include <stdlib.h>
#include <string.h>

typedef struct {
    HolRef ref;
    void *object;
    HolKind kind;
    uint32_t roots;
    const char *rule;
    uint32_t *ports;
    size_t count;
    char *grant_name;
} GraphEntry;

struct HolGraphStore {
    HolKernel *kernel;
    HolRef env;
    CettaU64Index syntax;
    GraphEntry *entries;
    size_t used, capacity;
    uint64_t theorems, syntax_count;
    uint64_t physical_commits[3], physical_declines[3];
    uint32_t *registers, *frame;
    size_t nregisters, register_cap, frame_arity, frame_len, frame_cap;
    HolGraphRule frame_rule;
};

static const char *const rule_names[] = {
    NULL, "REFL","ASSUME","BETA","TRANS","MK_COMB","EQ_MP","DEDUCT","ABS","INST","INST_TYPE"
};

static void *grow(void *old, size_t *cap, size_t need, size_t width) {
    if (need<=*cap) return old;
    if (need>SIZE_MAX/width) return NULL;
    size_t size=*cap ? *cap : 16;
    while (size<need && size<=SIZE_MAX/width/2) size*=2;
    if (size<need) size=need;
    void *p=realloc(old,size*width);
    if (p) *cap=size;
    return p;
}

static HolStatus words(HolGraphReply *r, size_t n) {
    if (n>SIZE_MAX/sizeof(*r->words)) return HOL_LIMIT;
    r->words=n ? calloc(n,sizeof *r->words) : NULL;
    if (n && !r->words) return HOL_NOMEM;
    r->count=n;
    return HOL_OK;
}

static HolStatus room(HolGraphStore *g, size_t count) {
    if (count>UINT32_MAX-g->used || g->used+count==SIZE_MAX) return HOL_LIMIT;
    GraphEntry *entries=grow(g->entries,&g->capacity,g->used+count+1,sizeof *entries);
    if (!entries) return HOL_NOMEM;
    g->entries=entries;
    return HOL_OK;
}

static GraphEntry *entry(HolGraphStore *g, uint32_t id) {
    return id && id<=g->used && g->entries[id].ref ? &g->entries[id] : NULL;
}

static HolStatus expose(HolGraphStore *g, HolKind kind, HolRef ref, uint64_t *out) {
    void *object=hk_ref_get(g->kernel,ref,kind,NULL);
    uint32_t id;
    if (!object) return HOL_MALFORMED;
    if (cetta_u64_index_find(&g->syntax,(uintptr_t)object,&id)) {
        hk_ref_drop(g->kernel,ref);
        *out=id;
        return HOL_OK;
    }
    HolStatus st=room(g,1);
    if (st==HOL_OK) {
        id=(uint32_t)(g->used+1);
        if (cetta_u64_index_insert(&g->syntax,(uintptr_t)object,id)!=CETTA_GSLT_U32_INDEX_INSERTED_V1)
            st=HOL_NOMEM;
    }
    if (st!=HOL_OK) { hk_ref_drop(g->kernel,ref); return st; }
    g->entries[++g->used]=(GraphEntry){.ref=ref,.object=object,.kind=kind};
    ++g->syntax_count;
    *out=id;
    return HOL_OK;
}

static void replace_env(HolGraphStore *g, HolRef env) {
    hk_ref_drop(g->kernel,g->env);
    g->env=env;
}

HolGraphStore *hol_graph_store_new(HolAxiomPolicy policy) {
    HolGraphStore *g=calloc(1,sizeof *g);
    if (!g) return NULL;
    g->kernel=hk_kernel_new_mode(NULL,RC_KERNEL_COMPILED);
    if (g->kernel) g->kernel->mam.term_hash_scope=CETTA_MAM_HC_ALWAYS;
    HolRef env=0;
    if (!g->kernel || hol_env_bare(g->kernel,&g->env)!=HOL_OK ||
        hol_env_set_axiom_policy(g->kernel,g->env,policy,&env)!=HOL_OK) {
        hol_graph_store_free(g);
        return NULL;
    }
    replace_env(g,env);
    return g;
}

void hol_graph_store_free(HolGraphStore *g) {
    if (!g) return;
    for (size_t i=1;i<=g->used;++i) {
        free(g->entries[i].ports);
        free(g->entries[i].grant_name);
    }
    free(g->entries); free(g->frame); free(g->registers);
    cetta_u64_index_free(&g->syntax);
    if (g->kernel) hol_kernel_free(g->kernel);
    free(g);
}

/* Reserve all occurrence metadata before calling a primitive or extending a
   theory. The commit only moves owned references into the reserved entries. */
static HolStatus prepare(GraphEntry *r, const char *rule, const uint32_t *ids, size_t n) {
    *r=(GraphEntry){.kind=HOL_KIND_THM,.rule=rule,.count=n};
    if (n>SIZE_MAX/sizeof(*ids)) return HOL_LIMIT;
    if (n) {
        r->ports=malloc(n*sizeof *ids);
        if (!r->ports) return HOL_NOMEM;
        memcpy(r->ports,ids,n*sizeof *ids);
    }
    return HOL_OK;
}

static uint32_t commit(HolGraphStore *g, GraphEntry r, HolRef ref) {
    r.ref=ref;
    r.object=hk_ref_get(g->kernel,ref,HOL_KIND_THM,NULL);
    g->entries[++g->used]=r;
    ++g->theorems;
    return (uint32_t)g->used;
}

typedef struct {
    HolGraphStore *graph;
    GraphEntry metadata;
    HolGraphReply *reply;
} Publication;

static void publish_physical(void *owner, HolRef result) {
    Publication *slot=owner;
    slot->reply->words[0]=commit(slot->graph,slot->metadata,result);
}

static HolStatus issue(HolGraphStore *g, HolGraphRule rule, const uint32_t *ids, size_t n,
                       HolGraphReply *r) {
    if (rule<=HGR_NONE || rule>HGR_INST_TYPE || !n) return HOL_MALFORMED;
    HolStatus st=room(g,1);
    if (st!=HOL_OK || (st=words(r,1))!=HOL_OK) return st;
    GraphEntry issued;
    st=prepare(&issued,rule_names[rule],ids,n);
    if (st!=HOL_OK) return st;
    HolRef small[4], *refs=n<=4 ? small : calloc(n,sizeof *refs);
    if (!refs) { free(issued.ports); return HOL_NOMEM; }
    for (size_t i=0;i<n;++i) {
        GraphEntry *arg=entry(g,ids[i]);
        if (!arg) { st=HOL_STALE; goto done; }
        refs[i]=arg->ref;
    }
    HolKernel *k=g->kernel;
    HolRef out=0;
    if (rule==HGR_ASSUME || rule==HGR_EQ_MP || rule==HGR_TRANS) {
        size_t index=rule==HGR_ASSUME ? 0 : rule==HGR_EQ_MP ? 1 : 2;
        Publication publication={g,issued,r};
        bool matched=false;
        st=hol_physical_fire(k,rule,(uint32_t)g->used+1,ids,refs,n,
                             publish_physical,&publication,&matched);
        if (st==HOL_OK) ++g->physical_commits[index];
        else if (st==HOL_REFUSED && !matched) ++g->physical_declines[index];
        goto done;
    }
    if (n==1 && rule==HGR_REFL) st=hol_REFL(k,refs[0],&out);
    else if (n==1 && rule==HGR_BETA) st=hol_BETA(k,refs[0],&out);
    else if (n==2 && rule==HGR_MK_COMB) st=hol_MK_COMB(k,refs[0],refs[1],&out);
    else if (n==2 && rule==HGR_DEDUCT) st=hol_DEDUCT_ANTISYM_RULE(k,refs[0],refs[1],&out);
    else if (n==2 && rule==HGR_ABS) st=hol_ABS(k,refs[0],refs[1],&out);
    else if ((n&1) && rule==HGR_INST) st=hol_INST(k,refs+1,n/2,refs[0],&out);
    else if ((n&1) && rule==HGR_INST_TYPE) st=hol_INST_TYPE(k,refs+1,n/2,refs[0],&out);
    else st=HOL_MALFORMED;
    if (st==HOL_OK) r->words[0]=commit(g,issued,out);
done:
    if (refs!=small) free(refs);
    if (st!=HOL_OK) free(issued.ports);
    return st;
}

static bool ids_room(uint32_t **ids, size_t *cap, size_t n) {
    if (!n) return true;
    uint32_t *p=grow(*ids,cap,n,sizeof *p);
    if (p) *ids=p;
    return p!=NULL;
}

static HolStatus schedule(HolGraphStore *g, HolGraphOp op, HolGraphRule rule,
                          const uint32_t *ids, size_t n, HolGraphReply *r) {
    if (op==HG_DAG) return issue(g,rule,ids,n,r);
    if (op==HG_FLAT_SET && n==2 && ids[0]<=g->nregisters && entry(g,ids[1])) {
        if (!ids_room(&g->registers,&g->register_cap,(size_t)ids[0]+1)) return HOL_NOMEM;
        g->registers[ids[0]]=ids[1];
        if (ids[0]==g->nregisters) ++g->nregisters;
        return HOL_OK;
    }
    if (op==HG_FLAT_CLEAR && !n) { g->nregisters=0; return HOL_OK; }
    if (op==HG_FLAT && n>=2 && ids[0]<=g->nregisters) {
        uint32_t dst=ids[0], small[4], *inputs=n-1<=4 ? small : calloc(n-1,sizeof *inputs);
        if (!inputs) return HOL_NOMEM;
        HolStatus st=HOL_OK;
        for (size_t i=1;i<n;++i) {
            if (ids[i]>=g->nregisters) { st=HOL_REFUSED; break; }
            inputs[i-1]=g->registers[ids[i]];
        }
        if (st==HOL_OK && !ids_room(&g->registers,&g->register_cap,(size_t)dst+1)) st=HOL_NOMEM;
        if (st==HOL_OK) st=issue(g,rule,inputs,n-1,r);
        if (inputs!=small) free(inputs);
        if (st==HOL_OK) {
            g->registers[dst]=(uint32_t)r->words[0];
            if (dst==g->nregisters) ++g->nregisters;
        }
        return st;
    }
    if (op==HG_FRAME_BEGIN && n==1 && !g->frame_rule && rule) {
        if (!ids_room(&g->frame,&g->frame_cap,ids[0])) return HOL_NOMEM;
        g->frame_rule=rule; g->frame_arity=ids[0]; g->frame_len=0;
        return HOL_OK;
    }
    if (op==HG_FRAME_CITE && n==1 && g->frame_rule && g->frame_len<g->frame_arity && entry(g,ids[0])) {
        g->frame[g->frame_len++]=ids[0]; return HOL_OK;
    }
    if (op==HG_FRAME_CANCEL && !n && g->frame_rule) {
        g->frame_rule=HGR_NONE; g->frame_len=0; return HOL_OK;
    }
    if (op==HG_FRAME_RETURN && !n && g->frame_rule && g->frame_len==g->frame_arity) {
        HolStatus st=issue(g,g->frame_rule,g->frame,g->frame_len,r);
        if (st==HOL_OK) { g->frame_rule=HGR_NONE; g->frame_len=0; }
        return st;
    }
    return HOL_REFUSED;
}

typedef struct { void *p; HolKind kind; } SyntaxEdge;
typedef struct {
    CettaU64Index seen;
    SyntaxEdge *todo;
    size_t count, cap;
} SyntaxWalk;

static bool visit(SyntaxWalk *walk, void *p, HolKind kind) {
    CettaGsltU32IndexInsertResultV1 status=cetta_u64_index_insert(&walk->seen,(uintptr_t)p,0);
    if (status==CETTA_GSLT_U32_INDEX_DUPLICATE_V1) return true;
    if (status!=CETTA_GSLT_U32_INDEX_INSERTED_V1) return false;
    SyntaxEdge *todo=grow(walk->todo,&walk->cap,walk->count+1,sizeof *todo);
    if (!todo) return false;
    walk->todo=todo; walk->todo[walk->count++]=(SyntaxEdge){p,kind};
    return true;
}

/* Follow an addressed proof and its syntax once. A theorem can cite another
   occurrence twice. Only earlier occurrences can occur among its inputs. */
static bool mark_entries(HolGraphStore *g, bool *marked, SyntaxWalk *walk) {
    for (size_t i=1;i<=g->used;++i) marked[i]=g->entries[i].roots!=0;
    for (size_t i=0;i<g->nregisters;++i) marked[g->registers[i]]=true;
    for (size_t i=0;i<g->frame_len;++i) marked[g->frame[i]]=true;
    for (size_t i=g->used;i>0;--i) {
        GraphEntry *v=&g->entries[i];
        if (!marked[i]) continue;
        if (v->kind==HOL_KIND_THM) {
            for (size_t j=0;j<v->count;++j) marked[v->ports[j]]=true;
            const HolThm *th=v->object;
            if (!visit(walk,th->concl,HOL_KIND_TERM)) return false;
            for (uint32_t j=0;j<th->nhyps;++j)
                if (!visit(walk,th->hyps[j],HOL_KIND_TERM)) return false;
        } else if (!visit(walk,v->object,v->kind)) return false;
    }
    while (walk->count) {
        SyntaxEdge item=walk->todo[--walk->count];
        uint32_t public_id;
        if (cetta_u64_index_find(&g->syntax,(uintptr_t)item.p,&public_id)) marked[public_id]=true;
        if (item.kind==HOL_KIND_TYPE) {
            const HolType *ty=item.p;
            for (uint32_t i=0;i<ty->nargs;++i)
                if (!visit(walk,ty->args[i],HOL_KIND_TYPE)) return false;
        } else {
            const HolTerm *tm=item.p;
            if (!visit(walk,tm->type,HOL_KIND_TYPE)) return false;
            if (tm->kind==HOL_TM_COMB || tm->kind==HOL_TM_ABS) {
                if (!visit(walk,tm->u.node.l,HOL_KIND_TERM) || !visit(walk,tm->u.node.r,HOL_KIND_TERM)) return false;
            }
        }
    }
    return true;
}

static void slab_thm_vector_counts(const HolSlabPool *pool, uint64_t *vectors, uint64_t *entries) {
    size_t hdr = (sizeof(HolSlabChunk) + 63u) & ~(size_t)63u;
    size_t stride = pool->stride;
    for (const HolSlabChunk *c = pool->chunks; c; c = c->next) {
        const unsigned char *base = (const unsigned char *)c + hdr;
        for (size_t i = 0; i < c->used; ++i) {
            const HolThm *th = (const HolThm *)(base + i * stride);
            if ((th->flags & HOL_THMF_ALIVE) && th->nhyps) { ++*vectors; *entries += th->nhyps; }
        }
    }
}

static void vector_counts(const HolKernel *k, uint64_t *vectors, uint64_t *entries) {
    *vectors=*entries=0;
    slab_thm_vector_counts(&k->thm_pool, vectors, entries);
    slab_thm_vector_counts(&k->thm_wide_pool, vectors, entries);
    for (size_t i=0;i<k->nthm_overflow;++i) {
        const HolThm *th=k->thm_overflow[i];
        if (th && th->nhyps) { ++*vectors; *entries+=th->nhyps; }
    }
    for (size_t bi=0;bi<k->deps.nbuckets;++bi) {
        const HolBucket *b=&k->deps.buckets[bi];
        for (uint8_t s=0;s<b->count;++s) {
            const HolDeps *deps=(const HolDeps *)b->slot[s];
            if (deps && deps->n) { ++*vectors; *entries+=deps->n; }
        }
    }
}

static HolStatus collect(HolGraphStore *g, HolGraphReply *r) {
    HolStatus st=words(r,6);
    if (st!=HOL_OK) return st;
    bool *marked=calloc(g->used+1,sizeof *marked);
    if (!marked) return HOL_NOMEM;
    SyntaxWalk walk={0};
    bool ok=mark_entries(g,marked,&walk);
    cetta_u64_index_free(&walk.seen); free(walk.todo);
    CettaU64Index surviving={0};
    for (size_t i=1;ok && i<=g->used;++i) {
        GraphEntry *v=&g->entries[i];
        if (marked[i] && v->kind!=HOL_KIND_THM)
            ok=cetta_u64_index_insert(&surviving,(uintptr_t)v->object,(uint32_t)i)==CETTA_GSLT_U32_INDEX_INSERTED_V1;
    }
    if (!ok) { free(marked); cetta_u64_index_free(&surviving); return HOL_NOMEM; }
    HolKernel *k=g->kernel;
    const size_t bytes=k->bytes_live, statements=k->thm_count;
    uint64_t vectors, entries;
    vector_counts(k,&vectors,&entries);
    for (size_t i=1;i<=g->used;++i) {
        GraphEntry *v=&g->entries[i];
        if (!v->ref || marked[i]) continue;
        ++r->words[0]; r->words[1]+=v->count;
        r->words[5]+=v->count*sizeof *v->ports;
        free(v->ports);
        hk_ref_drop(k,v->ref);
        /* Axiom labels belong to the receiving theory, whose declaration
           outlives the external occurrence handle. */
        *v=(GraphEntry){.grant_name=v->grant_name};
    }
    free(marked);
    cetta_u64_index_free(&g->syntax); g->syntax=surviving;
    hol_gc(k);
    uint64_t remaining, words_left;
    vector_counts(k,&remaining,&words_left);
    r->words[2]=statements-k->thm_count; r->words[3]=vectors-remaining;
    r->words[4]=entries-words_left;
    if (k->bytes_live<bytes) r->words[5]+=bytes-k->bytes_live;
    return HOL_OK;
}

static HolStatus declare_one(HolGraphStore *g, HolGraphOp op, const char *name,
                             const uint32_t *ids, size_t n, HolGraphReply *r) {
    if (n!=1) return HOL_MALFORMED;
    HolRef env=0, thm=0;
    GraphEntry *v=entry(g,ids[0]);
    HolKernel *k=g->kernel;
    HolStatus st;
    if (op==HG_NEW_TYPE) st=hol_new_type(k,g->env,name,ids[0],&env);
    else if (!v) return HOL_STALE;
    else if (op==HG_NEW_CONST) st=hol_new_constant(k,g->env,name,v->ref,&env);
    else {
        const bool ax=op==HG_AXIOM;
        if (v->kind!=HOL_KIND_TERM || (ax && !name)) return HOL_MALFORMED;
        if ((st=room(g,1))!=HOL_OK || (st=words(r,1))!=HOL_OK) return st;
        GraphEntry record;
        if ((st=prepare(&record,ax ? "AXIOM" : "DEFINE",ids,1))!=HOL_OK) return st;
        if (ax) {
            size_t len=strlen(name)+1;
            record.grant_name=malloc(len);
            if (!record.grant_name) { free(record.ports); return HOL_NOMEM; }
            memcpy(record.grant_name,name,len);
        }
        HolRef operand=g->entries[ids[0]].ref;
        st=ax ? hol_new_axiom(k,g->env,operand,&env,&thm) : hol_new_basic_definition(k,g->env,operand,&env,&thm);
        if (st==HOL_OK) r->words[0]=commit(g,record,thm);
        else { free(record.ports); free(record.grant_name); }
    }
    if (st==HOL_OK) replace_env(g,env);
    return st;
}

HolStatus hol_graph_store_typedef(HolGraphStore *g, const char *type, const char *abs,
                                  const char *rep, uint32_t witness, HolGraphReply *r) {
    *r=(HolGraphReply){0};
    if (!entry(g,witness) || g->entries[witness].kind!=HOL_KIND_THM) return HOL_STALE;
    HolStatus st=room(g,2);
    if (st!=HOL_OK || (st=words(r,2))!=HOL_OK) return st;
    GraphEntry a,b;
    if ((st=prepare(&a,"TYPEDEF_ABS",&witness,1))!=HOL_OK) return st;
    if ((st=prepare(&b,"TYPEDEF_REP",&witness,1))!=HOL_OK) { free(a.ports); return st; }
    HolRef env=0,left=0,right=0;
    st=hol_new_basic_type_definition(g->kernel,g->env,type,abs,rep,g->entries[witness].ref,&env,&left,&right);
    if (st!=HOL_OK) { free(a.ports); free(b.ports); return st; }
    r->words[0]=commit(g,a,left); r->words[1]=commit(g,b,right);
    replace_env(g,env);
    return HOL_OK;
}

static HolStatus syntax(HolGraphStore *g,HolGraphOp op,const char *name,const uint32_t *ids,
                        size_t n,HolGraphReply *r) {
    HolKernel *k=g->kernel;
    HolRef v=0;
    HolStatus st=words(r,1);
    if (st!=HOL_OK) return st;
    HolKind kind=HOL_KIND_TERM;
    HolRef small[4], *args=n<=4 ? small : calloc(n,sizeof *args);
    if (!args) return HOL_NOMEM;
    for (size_t i=0;i<n;++i) {
        GraphEntry *input=entry(g,ids[i]);
        if (!input) { st=HOL_STALE; goto done; }
        args[i]=input->ref;
    }
    if (op==HG_TYPE) { kind=HOL_KIND_TYPE; st=hol_mk_type(k,g->env,name,args,n,&v); }
    else if (op==HG_TYVAR && !n) { kind=HOL_KIND_TYPE; st=hol_mk_vartype(k,name,&v); }
    else if (op==HG_CONST_TYPE && !n) { kind=HOL_KIND_TYPE; st=hol_get_const_type(k,g->env,name,&v); }
    else if (op==HG_VAR && n==1) st=hol_mk_var(k,name,args[0],&v);
    else if (op==HG_CONST && n==1) st=hol_mk_const_at(k,g->env,name,args[0],&v);
    else if (op==HG_APP && n==2) st=hol_mk_comb(k,args[0],args[1],&v);
    else if (op==HG_LAM && n==2) st=hol_mk_abs(k,args[0],args[1],&v);
    else if (op==HG_EQ && n==2) st=hol_mk_eq(k,args[0],args[1],&v);
    else if (op==HG_TYPEOF && n==1) { kind=HOL_KIND_TYPE; st=hol_type_of(k,args[0],&v); }
    else if (op==HG_CONCL && n==1) st=hol_thm_concl(k,args[0],&v);
    else st=HOL_MALFORMED;
    if (st==HOL_OK) st=expose(g,kind,v,&r->words[0]);
done:
    if (args!=small) free(args);
    return st;
}

static HolStatus destruct(HolGraphStore *g, HolGraphOp op, HolRef term, HolGraphReply *r) {
    HolKernel *k=g->kernel;
    HolRef parts[2];
    HolStatus st=words(r,2);
    if (st!=HOL_OK) return st;
    if (op==HG_DEST_EQ) st=hol_dest_eq(k,term,&parts[0],&parts[1]);
    else {
        HolTermKind tag=op==HG_DEST_LAM ? HOL_TERM_ABS : HOL_TERM_COMB;
        if (hol_term_kind(k,term)!=tag) return HOL_REFUSED;
        st=hol_term_part(k,term,0,&parts[0]);
        if (st==HOL_OK && (st=hol_term_part(k,term,1,&parts[1]))!=HOL_OK) hk_ref_drop(k,parts[0]);
    }
    if (st!=HOL_OK) return st;
    if ((st=expose(g,HOL_KIND_TERM,parts[0],r->words))!=HOL_OK) {
        hk_ref_drop(k,parts[1]); return st;
    }
    return expose(g,HOL_KIND_TERM,parts[1],r->words+1);
}

HolStatus hol_graph_store_call(HolGraphStore *g, HolGraphOp op, const char *name, HolGraphRule rule,
                               const uint32_t *ids, size_t n, HolGraphReply *r) {
    *r=(HolGraphReply){0};
    if (op>=HG_DAG && op<=HG_FRAME_CANCEL)
        return schedule(g,op,rule,ids,n,r);
    if (op==HG_DEFINE || op==HG_NEW_TYPE || op==HG_NEW_CONST || op==HG_AXIOM)
        return declare_one(g,op,name,ids,n,r);
    HolKernel *k=g->kernel;
    if (op==HG_PHYSICAL_STATS && !n) {
        HolStatus st=words(r,6);
        if (st==HOL_OK) for (size_t i=0;i<3;++i) {
            r->words[2*i]=g->physical_commits[i]; r->words[2*i+1]=g->physical_declines[i];
        }
        return st;
    }
    if (op==HG_STATS && !n) {
        HolStatus st=words(r,3);
        if (st==HOL_OK) {
            r->words[0]=g->theorems;
            r->words[1]=hol_ck_stats_for_kernel(k).rule_apps;
            r->words[2]=g->syntax_count;
        }
        return st;
    }
    if (op==HG_COLLECT && !n) return collect(g,r);
    if (op==HG_TYPE_ARITY && !n) {
        uint32_t arity;
        HolStatus st=hol_get_type_arity(k,g->env,name,&arity);
        if (st==HOL_OK && (st=words(r,1))==HOL_OK) r->words[0]=arity;
        return st;
    }
    GraphEntry *v=n ? entry(g,ids[0]) : NULL;
    if (v && n==1 && op==HG_RETAIN) {
        if (v->roots==UINT32_MAX) return HOL_LIMIT;
        ++v->roots; return HOL_OK;
    }
    if (v && n==1 && op==HG_RELEASE && v->roots) { --v->roots; return HOL_OK; }
    if (v && n==1 && op>=HG_DEST_EQ && op<=HG_DEST_APP) return destruct(g,op,v->ref,r);
    if (v && n==2 && op==HG_ACONV && entry(g,ids[1])) {
        bool equal=false;
        HolStatus st=hol_aconv(k,v->ref,g->entries[ids[1]].ref,&equal);
        if (st==HOL_OK && (st=words(r,1))==HOL_OK) r->words[0]=equal;
        return st;
    }
    if (v && v->kind==HOL_KIND_THM && n==1) {
        const HolThm *th=v->object;
        if (op==HG_SUPPORT) {
            size_t count=th->deps ? th->deps->n : 0;
            HolStatus st=words(r,count);
            if (st==HOL_OK) for (size_t i=0;i<count;++i)
                r->words[i]=(uint64_t)th->deps->ax[i]->depth+1;
            return st;
        }
        if (op==HG_PORTS) {
            HolStatus st=words(r,v->count);
            if (st==HOL_OK) {
                strcpy(r->rule,v->rule);
                for (size_t i=0;i<v->count;++i) r->words[i]=v->ports[i];
            }
            return st;
        }
        if (op==HG_HYPS) {
            HolRef proof=v->ref;
            HolStatus st=words(r,th->nhyps);
            for (uint32_t i=0;st==HOL_OK && i<th->nhyps;++i) {
                HolRef hyp;
                st=hol_thm_hyp(k,proof,i,&hyp);
                if (st==HOL_OK) st=expose(g,HOL_KIND_TERM,hyp,r->words+i);
            }
            return st;
        }
    }
    return syntax(g,op,name,ids,n,r);
}

/* One retained native MgThm can enter any Tier-0 view and return by identity.
   The source declaration and the eight proof witnesses all use one MgTheory. */
#include "native/megalodon/mg_live_guest.h"
#include "native/megalodon/mg_worker.h"
#include "native/megalodon/mg_compiled_kernel.h"
#include "native/megalodon/mg_library.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

static const TcGuestProvider *p;
#define N(n) ((TcGuestValue){.sort=TCG_NUMBER,.value=(n)})
#define TEXT(s) ((TcGuestValue){.sort=TCG_TEXT,.text=(s),.length=strlen(s)})
#define PROOF(n) ((TcGuestValue){.sort=TCG_PROOF,.value=(n)})
#define ARGS(...) ((TcGuestValue[]){{0},__VA_ARGS__}+1), (sizeof((TcGuestValue[]){{0},__VA_ARGS__})/sizeof(TcGuestValue)-1)
#define BUILD(s,op,...) one(s,TCG_BUILD,op,ARGS(__VA_ARGS__))
#define ISSUE(s,op,...) one(s,TCG_INFER,op,ARGS(__VA_ARGS__))
#define INSPECT(s,op,...) call(s,TCG_INSPECT,op,ARGS(__VA_ARGS__))
static TcGuestReply call(void *s,TcGuestAction a,TcGuestOpcode o,TcGuestValue *v,size_t n) {
    TcGuestReply r={0};
    assert(p->call(s,a,o,v,n,&r)==TCG_OK);
    return r;
}
static TcGuestValue one(void *s,TcGuestAction a,TcGuestOpcode o,TcGuestValue *v,size_t n) {
    TcGuestReply r=call(s,a,o,v,n);
    assert(r.count==1 && r.fields[0].value>0);
    return r.fields[0];
}
static void deny(void *s,TcGuestAction a,TcGuestOpcode o,TcGuestValue *v,size_t n) {
    TcGuestReply r={.count=17};
    assert(p->call(s,a,o,v,n,&r)==TCG_REFUSED && !r.count && !r.fields);
}
static TcGuestValue inspect(void *s,TcGuestOpcode op,TcGuestValue arg) {
    return one(s,TCG_INSPECT,op,&arg,1);
}

/* Reissue the exact operands with the other kernel. The original
   occurrence and its entire parent chain stay in the same store. */
static void native_agrees(MgTheory *theory,void *s,TcGuestValue addr,MgRule rule) {
    MgThm *compiled=NULL,*oracle=NULL;
    assert(mg_live_guest_export(s,(uint32_t)addr.value,&compiled)==TCG_OK);
    assert(compiled->witness.rule==rule && compiled->origin==MG_THM_STEP);
    pthread_mutex_lock(&theory->lock);
    MgKernelMode previous=theory->kernel_mode;
    assert(previous==MG_KERNEL_COMPILED || previous==MG_KERNEL_DIFF ||
           previous==MG_KERNEL_NATIVE_ORACLE);
    theory->kernel_mode=previous==MG_KERNEL_COMPILED ? MG_KERNEL_NATIVE_ORACLE : MG_KERNEL_COMPILED;
    assert(mg_thm_step(theory,&compiled->witness,compiled->judgment.ctx,
                       compiled->premises,compiled->premise_count,NULL,NULL,&oracle)==MG_OK);
    theory->kernel_mode=previous;
    /* Independent source reading of the eight small test derivations only. */
    MgPf *syntax=NULL;
    MgTm *source=NULL;
    MgCheck check;
    MgBudget budget;
    mg_budget_init(&budget,0);
    mg_check_init(&check,mg_theory_snapshot(theory),&budget,NULL);
    assert(mg_thm_tree(&theory->store,compiled,&syntax)==MG_OK && syntax);
    assert(mg_ck_infer_proof(mg_ck_for_theory(theory),&check,compiled->judgment.ctx,
                             syntax,false,&source)==MG_OK && source==compiled->judgment.prop);
    assert(mg_judgment_eq(oracle->judgment,compiled->judgment) && oracle->premise_count==compiled->premise_count);
    for (unsigned j=0;j<compiled->premise_count;++j) assert(oracle->premises[j]==compiled->premises[j]);
    mg_thm_release(oracle); mg_thm_release(compiled);
    pthread_mutex_unlock(&theory->lock);
}

static MgStatus read_one(void *state,MgTheory *theory,uint64_t addr,MgRow *out,const char **reason) {
    (void)theory; (void)reason;
    if (addr) return MG_MALFORMED;
    *out=*(MgRow *)state;
    return MG_OK;
}
static uint64_t fixed_revision(void *state) { (void)state; return 0; }

int main(void) {
    MgStatus st;
    MgTheory *theory=mg_theory_new(MG_PROFILE_EGAL,"attached",&st);
    MgTheory *second=mg_theory_new(MG_PROFILE_EGAL,"other",&st);
    assert(theory && second);
    p=mg_live_guest_provider();
    void *s=NULL,*other=NULL;
    assert(mg_live_guest_open(theory,&s)==TCG_OK && mg_live_guest_open(second,&other)==TCG_OK);
    deny(s,TCG_INSPECT,TCG_NAMED,ARGS(TEXT("law")));
    pthread_mutex_lock(&theory->lock);
    MgStore *store=&theory->store;
    MgTp *pt=mg_tp_prop(store);
    MgTm *var=mg_tm_db(store,0);
    MgTm *source=mg_tm_all(store,pt,mg_tm_imp(store,var,var));
    uint32_t law=mg_name_intern(store,"law",3), alias=mg_name_intern(store,"alias",5);
    assert(mg_theory_associate_known(theory,law,source)==MG_OK);
    MgItem item={.kind=MG_ITEM_KNOWN,.name=law,.prop=source};
    assert(mg_theory_admit(theory,NULL,&item,0,NULL)==MG_OK);
    MgThm *ordinary=NULL;
    assert(mg_thm_from_known(theory,law,NULL,&ordinary)==MG_OK);
    pthread_mutex_unlock(&theory->lock);

    uint32_t id=0,otherid=88;
    assert(mg_live_guest_import(s,ordinary,&id)==TCG_OK && id);
    assert(mg_live_guest_import(other,ordinary,&otherid)==TCG_REFUSED && !otherid);
    MgThm *same=NULL;
    assert(mg_live_guest_export(s,id,&same)==TCG_OK && same==ordinary);
    mg_thm_release(same);
    assert(inspect(s,TCG_NAMED,TEXT("law")).value==id);

    TcGuestValue g=one(s,TCG_BUILD,TCG_EMPTY,NULL,0), prop=one(s,TCG_BUILD,TCG_PROP,NULL,0), db=BUILD(s,TCG_DB,N(0));
    TcGuestValue grant=PROOF(id), known=ISSUE(s,TCG_KNOWN,g,grant);
    assert(inspect(s,TCG_PARENTS,known).value==id);
    TcGuestValue f=inspect(s,TCG_CONCL,grant);
    TcGuestValue arrow=ISSUE(s,TCG_PTMAP,g,known,f);
    TcGuestValue applied=ISSUE(s,TCG_PPFAP,g,arrow,known);
    TcGuestReply parents=INSPECT(s,TCG_PARENTS,applied);
    assert(parents.count==2 && parents.fields[0].value==arrow.value && parents.fields[1].value==known.value);
    assert(inspect(s,TCG_SUPPORT,applied).value==grant.value);
    assert(INSPECT(s,TCG_CHECK,applied,g,f).count==0);
    TcGuestValue tg=BUILD(s,TCG_TYPEBIND,g), bg=BUILD(s,TCG_BIND,tg,prop);
    TcGuestValue hctx=BUILD(s,TCG_ASSUME,bg,db), h=ISSUE(s,TCG_HYP,hctx,N(0));
    deny(s,TCG_INFER,TCG_PLAM,ARGS(tg,db,h));
    TcGuestValue impl=ISSUE(s,TCG_PLAM,bg,db,h), all=ISSUE(s,TCG_TLAM,tg,prop,impl);
    MgCkState *ck=mg_ck_for_theory(theory);
    uint64_t before_calls=mg_ck_stats(ck).calls;
    TcGuestValue poly=ISSUE(s,TCG_TPLAM,g,all);
    /* This primitive dispatches through the compiled module only in
     * compiled mode. Its judgment is compared below in every mode. */
    if (theory->kernel_mode == MG_KERNEL_COMPILED)
        assert(mg_ck_stats(ck).calls > before_calls);
    else
        assert(mg_ck_stats(ck).calls == before_calls);
    TcGuestValue specialized=ISSUE(s,TCG_PTPAP,g,poly,prop);
    TcGuestValue set_term=BUILD(s,TCG_PRIM,N(2)), free_type=BUILD(s,TCG_TVAR,N(0));
    deny(s,TCG_INFER,TCG_PTMAP,ARGS(g,known,set_term));
    deny(s,TCG_INFER,TCG_PPFAP,ARGS(g,known,known));
    deny(s,TCG_INFER,TCG_PTPAP,ARGS(g,poly,free_type));
    deny(s,TCG_INFER,TCG_TPLAM,ARGS(tg,all));
    MgThm *universal=NULL,*denied=NULL;
    assert(mg_live_guest_export(s,(uint32_t)poly.value,&universal)==TCG_OK);
    pthread_mutex_lock(&theory->lock);
    MgWitness unformed={.rule=MG_RULE_TYPE_APP,.type=mg_tp_var(store,0)};
    assert(mg_thm_step(theory,&unformed,NULL,&universal,1,NULL,NULL,&denied)==MG_REFUSED && !denied);
    pthread_mutex_unlock(&theory->lock);
    mg_thm_release(universal);
    native_agrees(theory,s,h,MG_RULE_HYP);
    native_agrees(theory,s,known,MG_RULE_KNOWN);
    native_agrees(theory,s,arrow,MG_RULE_TERM_APP);
    native_agrees(theory,s,applied,MG_RULE_PROOF_APP);
    native_agrees(theory,s,impl,MG_RULE_PROOF_LAM);
    native_agrees(theory,s,all,MG_RULE_TERM_LAM);
    native_agrees(theory,s,specialized,MG_RULE_TYPE_APP);
    native_agrees(theory,s,poly,MG_RULE_TYPE_LAM);
    assert(INSPECT(s,TCG_SUPPORT,specialized).count==0);
    assert(mg_live_guest_export(s,(uint32_t)applied.value,&same)==TCG_OK);
    assert(same->origin==MG_THM_STEP && same->witness.rule==MG_RULE_PROOF_APP && same->premise_count==2);
    assert(same->theory==theory && same->judgment.ctx==store->ctx_empty && same->judgment.prop==source);
    pthread_mutex_lock(&theory->lock);
    assert(mg_thm_publish(theory,same,alias,source,NULL,NULL,NULL)==MG_OK);
    pthread_mutex_unlock(&theory->lock);
    TcGuestValue published=inspect(s,TCG_NAMED,TEXT("alias"));
    assert(inspect(s,TCG_SUPPORT,published).value==grant.value);
    pthread_mutex_lock(&theory->lock);
    uint32_t hole=mg_name_intern(store,"hole",4);
    item=(MgItem){.kind=MG_ITEM_HOLE,.name=hole,.prop=source};
    assert(mg_theory_admit(theory,NULL,&item,0,NULL)==MG_OK);
    pthread_mutex_unlock(&theory->lock);
    pthread_mutex_lock(&theory->lock);
    MgThm *tree=NULL;
    assert(mg_thm_check_tree(theory,store->ctx_empty,mg_pf_known(store,law),NULL,NULL,&tree)==MG_OK);
    pthread_mutex_unlock(&theory->lock);
    uint32_t tree_id=0;
    assert(mg_live_guest_import(s,tree,&tree_id)==TCG_OK && tree_id);
    assert(inspect(s,TCG_SUPPORT,PROOF(tree_id)).value==grant.value);
    TcGuestReply tree_reply={.count=1};
    assert(p->call(s,TCG_INSPECT,TCG_PARENTS,ARGS(PROOF(tree_id)),&tree_reply)==TCG_INCOMPLETE);
    assert(!tree_reply.count && !tree_reply.fields);
    mg_thm_release(tree);
    /* A finished row-session proof has no underlying MgPf tree to replay. */
    pthread_mutex_lock(&theory->lock);
    MgRow row={.witness={.rule=MG_RULE_KNOWN,.name=law},.conclusion={store->ctx_empty,source}};
    MgRowSource rows={.context=&row,.revision=fixed_revision,.read=read_one};
    MgSession *session=mg_session_begin_mode(theory,rows,true,&st);
    MgSessionReport report;
    MgBudget allowance; mg_budget_init(&allowance,0);
    uint64_t schedule=0;
    assert(session && mg_session_resume(session,&schedule,1,1,&allowance,&report)==MG_OK);
    MgThm *row_theorem=NULL;
    assert(mg_session_theorem(session,0,NULL,&row_theorem)==MG_OK);
    mg_session_release(session);
    MgPf *missing=NULL;
    assert(mg_thm_tree(store,row_theorem,&missing)==MG_REFUSED && !missing);
    pthread_mutex_unlock(&theory->lock);
    uint32_t row_id=0;
    assert(mg_live_guest_import(s,row_theorem,&row_id)==TCG_OK);
    mg_thm_release(row_theorem);
    TcGuestValue from_checkpoint=ISSUE(s,TCG_PTMAP,g,PROOF(row_id),f);
    assert(inspect(s,TCG_PARENTS,from_checkpoint).value==row_id);
    assert(inspect(s,TCG_CONCL,from_checkpoint).value==inspect(s,TCG_CONCL,arrow).value);
    TcGuestValue hh=inspect(s,TCG_NAMED,TEXT("hole"));
    TcGuestValue hi=ISSUE(s,TCG_KNOWN,g,hh);
    assert(inspect(s,TCG_SUPPORT,hi).value==hh.value);
    TcGuestReply authority=INSPECT(s,TCG_RULE_NAME,hh);
    assert(authority.count==1 && authority.fields[0].length==4 && !memcmp(authority.fields[0].text,"HOLE",4));
    pthread_mutex_lock(&theory->lock);
    assert(mg_theory_fill_hole(theory,NULL,hole,mg_pf_known(store,law),0,NULL)==MG_OK);
    pthread_mutex_unlock(&theory->lock);
    assert(inspect(s,TCG_SUPPORT,hi).value==grant.value);
    mg_thm_release(same);
    pthread_mutex_lock(&theory->lock);
    assert(mg_theory_withdraw(theory,law,MG_NS_KNOWN)==MG_OK);
    pthread_mutex_unlock(&theory->lock);
    deny(s,TCG_INSPECT,TCG_NAMED,ARGS(TEXT("alias")));
    deny(s,TCG_INFER,TCG_KNOWN,ARGS(g,grant));
    assert(mg_live_guest_export(s,(uint32_t)applied.value,&same)==TCG_REFUSED && !same);
    assert(mg_live_guest_export(s,(uint32_t)specialized.value,&same)==TCG_OK);
    p->close(s); p->close(other);
    assert(same->theory==theory);
    mg_thm_release(same); mg_thm_release(ordinary);
    mg_theory_release(theory); mg_theory_release(second); mg_deep_call_shutdown();
    puts("PASS Megalodon attached store: exact theorem identity, eight rules, contexts, support, publication and withdrawal");
}

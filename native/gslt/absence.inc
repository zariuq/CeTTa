/* An absent judgment requires a fully specified request, and the
 * dependency back to the caller must be acyclic. Positive recursion
 * remains available. Check the resolved declarations, including local
 * signs and handed arguments, before either executable consumes them. */
typedef struct QuestionEdge {
    size_t from, to;
    const char *label;
    size_t offset;
    bool negative;
    struct QuestionEdge *next, *sibling;
} QuestionEdge;

static bool has_absence(GsltReader *o, CeTree *p) {
    if (tag(o,p,"JPAbsent") || tag(o,p,"PrAbsent")) return true;
    for (size_t i=0;i<p->len;++i) if (has_absence(o,child(p,i))) return true;
    return false;
}

/* Index zero denotes the shared step and conversion service. A
 * computed judgment also calls this service, even without inferences. */
static void asks(GsltReader *o, Theory *t, Judgment *caller, Judgment *target,
                 CeTree *at, const char *label, bool negative) {
    if (!t->checks_absence) return;
    QuestionEdge *edge=ce_alloc(o->arena,sizeof(*edge));
    *edge=(QuestionEdge){.from=caller?1+(size_t)(caller-t->judgments):0,
                         .to=target?1+(size_t)(target-t->judgments):0,
                         .offset=at?at->offset:0,.label=label,.negative=negative,.next=t->questions};
    t->questions=edge;
}

static bool check_question_order(GsltReader *o, Theory *t) {
    if (!t->checks_absence) return true;
    size_t n=t->njudgments+1;
    for (size_t i=0;i<t->njudgments;++i)
        if (t->judgments[i].observation) asks(o,t,t->judgments+i,NULL,NULL,NULL,false);
    QuestionEdge **heads=ce_alloc(o->arena,n*sizeof(*heads));
    for (QuestionEdge *e=t->questions;e;e=e->next) {
        e->sibling=heads[e->from];
        heads[e->from]=e;
    }
    bool *seen=ce_alloc(o->arena,n*sizeof(*seen));
    size_t *todo=ce_alloc(o->arena,n*sizeof(*todo));
    for (QuestionEdge *e=t->questions;e;e=e->next) {
        if (!e->negative) continue;
        memset(seen,0,n*sizeof(*seen));
        size_t used=1;
        todo[0]=e->to;
        seen[e->to]=true;
        while (used && !seen[e->from]) {
            for (QuestionEdge *p=heads[todo[--used]];p;p=p->sibling)
                if (!seen[p->to]) {
                    seen[p->to]=true;
                    todo[used++]=p->to;
                }
        }
        if (seen[e->from])
            return ce_error(o->error,e->offset,"absence of %s depends on its caller in %s",
                            t->judgments[e->to-1].name,e->label);
    }
    return true;
}

static void premise_dependencies(Frame *f, Judgment *goal, CeTree *ps) {
    GsltReader *o=f->o;
    for (size_t i=0;i<ps->len;++i) {
        CeTree *p=child(ps,i);
        if (tag(o,p,"JPFresh") || tag(o,p,"JPFreshWith") || tag(o,p,"JPWith")) {
            premise_dependencies(f,goal,child(p,p->len-1));
            continue;
        }
        if (tag(o,p,"JPApart")) continue;
        Judgment *j=NULL;
        bool negative=tag(o,p,"JPAbsent");
        if (negative || tag(o,p,"JPCall")) {
            CeTree *call=child(p,negative?1:0);
            j=inference_head(f,call);
        }
        asks(o,f->theory,goal,j,p,f->rule,negative);
    }
}

/* A formal that is only declared is not supplied. It must occur in a
 * goal input or an earlier producing premise. A scoped hypothesis
 * accompanies every question asked in its body. A shadowing fresh
 * name is a different value and cannot supply an outer formal. */
static bool supplied_before_absence(Frame *f, CeTree *ps, const char *name,
                                     bool visible, bool assumed, bool *known) {
    GsltReader *o=f->o;
    for (size_t i=0;!*known && i<ps->len;++i) {
        CeTree *p=child(ps,i);
        bool both=tag(o,p,"JPFreshWith"), fresh=both || tag(o,p,"JPFresh");
        bool given=both || tag(o,p,"JPWith");
        if (fresh || given) {
            bool local=visible && !(fresh && same(name,name_of(o,child(p,1))));
            bool needs=assumed || (given && local && uses_name(o,child(p,both?4:1),name));
            if (!supplied_before_absence(f,child(p,p->len-1),name,local,needs,known)) return false;
        } else if (assumed || (visible && uses_name(o,p,name))) {
            if (tag(o,p,"JPAbsent"))
                return ce_error(o->error,p->offset,"no value for %s before the absence test in %s",name,f->rule);
            *known=true;
        }
    }
    return true;
}

static bool check_inference_questions(Frame *f, CeTree *ps, CeTree *call, Judgment *goal) {
    if (!ps || !f->theory->checks_absence) return true;
    premise_dependencies(f,goal,ps);
    if (!has_absence(f->o,ps)) return true;
    bool infix=tag(f->o,call,"JSigned");
    CeTree *args=child(call,infix?0:1);
    size_t inputs=goal->inputs-prefix_count(goal->telescope);
    size_t count=0;
    for (Var *v=f->vars;v;v=v->next) ++count;
    Var **order=ce_alloc(f->o->arena,count*sizeof(*order));
    size_t at=count;
    for (Var *v=f->vars;v;v=v->next) order[--at]=v;
    for (;at<count;++at) {
        Var *v=order[at];
        bool known=false;
        for (size_t i=0;!known && i<inputs;++i)
            known=uses_name(f->o,infix?child(args,i?i+1:0):child(child(args,i),0),v->name);
        if (!supplied_before_absence(f,ps,v->name,true,false,&known)) return false;
    }
    return true;
}

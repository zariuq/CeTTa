/* Check proof rows against an independently supplied question. Consumers
 * in this file never call the formula searcher. Elementary observations
 * (typed equality, label matching, finite domain and partition enumeration)
 * are shared with it. An open premise cannot certify either polarity. */
#include "evidence_io.h"
#include "../../src/utf8.h"

typedef struct {
    ProofRow *row;
    size_t position;
} Premises;

typedef struct Replay {
    Premises current;
    ProofNumbers walk, ranks;
    size_t height;
    bool used_walk, used_ranks, selected;
} Replay;

/* The certificate has a fixed order of fields, but a client may indent it
 * and choose another JSON spelling for the same text (e.g. LF or Unicode). */
static int json_unit(OslfEvidence *s) {
    if (s->end-s->at<4) return -1;
    int x=0;
    for (size_t i=0;i<4;++i) {
        int c=(unsigned char)*s->at++;
        if (c>='0' && c<='9') x=x*16+c-'0';
        else if (c>='A' && c<='F') x=x*16+c-'A'+10;
        else if (c>='a' && c<='f') x=x*16+c-'a'+10;
        else return -1;
    }
    return x;
}

static int json_scalar(OslfEvidence *s) {
    if (s->at==s->end || (unsigned char)*s->at<32) return -1;
    if (*s->at=='"') { ++s->at; return -2; }
    if (*s->at!='\\') {
        uint32_t c,width;
        if (!cetta_utf8_decode_one((const uint8_t *)s->at,(size_t)(s->end-s->at),0,&c,&width)) return -1;
        s->at+=width;
        return (int)c;
    }
    if (++s->at==s->end) return -1;
    int c=*s->at++;
    switch (c) {
    case '"': case '\\': case '/': return c;
    case 'b': return '\b';
    case 'f': return '\f';
    case 'n': return '\n';
    case 'r': return '\r';
    case 't': return '\t';
    case 'u': break;
    default: return -1;
    }
    int a=json_unit(s);
    if (a<0xd800 || a>0xdfff) return a;
    if (a>0xdbff || s->end-s->at<6 || s->at[0]!='\\' || s->at[1]!='u') return -1;
    s->at+=2;
    int b=json_unit(s);
    return b>=0xdc00 && b<=0xdfff?0x10000+((a-0xd800)<<10)+b-0xdc00:-1;
}

static bool display_json(OslfEvidence *s, const char *text, size_t length) {
    OslfEvidence copy=*s;
    if (evidence_prefix(&copy,text,length)) { *s=copy; return true; }
    OslfEvidence expected={text,text+length};
    while (!evidence_end(&expected)) {
        if (evidence_char(&expected,'"')) {
            if (!evidence_char(s,'"')) return false;
            int c;
            do {
                c=json_scalar(&expected);
                if (c==-1 || c!=json_scalar(s)) return false;
            } while (c!=-2);
        } else {
            const char *start=expected.at++;
            if (!strchr("{[:,]}",*start))
                while (expected.at<expected.end && !strchr("{[:,]} \n\t\r",*expected.at)) ++expected.at;
            if (!evidence_prefix(s,start,(size_t)(expected.at-start))) return false;
        }
    }
    return true;
}

static bool literal_json(OslfEvidence *s, const char *literal) {
    return display_json(s,literal,strlen(literal));
}

/* Decode a JSON string without treating its contents as a command.
 * The encoded length bounds the UTF-8 output, including surrogate pairs.
 * The second pass is needed only for a judgment report or its goal. */
static bool receipt_string(Graph *g, OslfEvidence *s, const char **target) {
    if (!evidence_char(s,'"')) return false;
    OslfEvidence text=*s;
    int c;
    while ((c=json_scalar(s))>0) {}
    if (c!=-2) return false;
    if (!target) return true;
    uint8_t *start=ce_alloc(&g->arena,(size_t)(s->at-text.at)), *end=start;
    while ((c=json_scalar(&text))>0) {
        uint8_t bytes[4];
        size_t n=cetta_utf8_encode((uint32_t)c,bytes);
        if (!n) return false;
        memcpy(end,bytes,n);
        end+=n;
    }
    *end=0;
    *target=(char *)start;
    return true;
}

/* The observation table holds each selected witness once. Use its
 * source as an index, then check the full proof at the actual subject.
 * The ordinary display check still consumes every byte afterwards. */
static bool read_witness_rows(Graph *g, OslfEvidence s) {
    size_t left=g->work;
    do {
        const char *term, *sort, *direction;
        if (!literal_json(&s,"{\"term\":") || !receipt_string(g,&s,&term) ||
            !literal_json(&s,",\"direction\":") || !receipt_string(g,&s,&direction) ||
            (!same(direction,"forward") && !same(direction,"backward")) ||
            !literal_json(&s,",\"complete\":false,\"status\":\"selected witnesses\",\"source_sort\":") ||
            !receipt_string(g,&s,&sort)) return false;
        const char *optional[]={",\"provider\":",",\"parameters\":",",\"representative\":"};
        for (size_t i=0;i<sizeof(optional)/sizeof(*optional);++i) {
            OslfEvidence extra=s;
            if (literal_json(&extra,optional[i])) {
                if (!receipt_string(g,&extra,NULL)) return false;
                s=extra;
            }
        }
        if (!literal_json(&s,",\"edges\":[")) return false;
        do {
            if (!left) return false;
            --left;
            OfferedStep *step=ce_alloc(&g->arena,sizeof(*step));
            *step=(OfferedStep){.sort=sort,.source=term,.inverse=same(direction,"backward"),.next=g->offers};
            if (!receipt_string(g,&s,&step->edge)) return false;
            g->offers=step;
        } while (evidence_char(&s,','));
        if (!literal_json(&s,"],\"targets\":[")) return false;
        do {
            if (!receipt_string(g,&s,NULL)) return false;
        } while (evidence_char(&s,','));
        if (!literal_json(&s,"]}")) return false;
    } while (evidence_char(&s,','));
    return evidence_char(&s,']');
}

/* Find proof terms before visiting their obligations in the graph. */
static bool read_receipts(Graph *g, OslfEvidence scan) {
    size_t depth=2;
    while (scan.at<scan.end && depth) {
        if (*scan.at=='"') {
            if (!receipt_string(g,&scan,NULL)) return false;
            continue;
        }
        if (*scan.at==',' && depth==1) {
            OslfEvidence s=scan;
            if (literal_json(&s,",\"judgment_observations\":[")) {
                do {
                    Answer *item=ce_alloc(&g->arena,sizeof(*item));
                    if (!literal_json(&s,"{\"goal\":") || !receipt_string(g,&s,&item->goal) ||
                        !literal_json(&s,",\"report\":") || !receipt_string(g,&s,&item->report) ||
                        !evidence_char(&s,'}')) return false;
                    item->next=g->submitted;
                    g->submitted=item;
                } while (evidence_char(&s,','));
                if (!evidence_char(&s,']')) return false;
                if (!g->selected) return true;
                scan=s;
                continue;
            }
            s=scan;
            if (g->selected && literal_json(&s,",\"observations\":[")) return read_witness_rows(g,s);
        }
        char c=*scan.at++;
        if (c=='[' || c=='{') ++depth;
        else if (c==']' || c=='}') --depth;
    }
    return !g->selected;
}

static bool indices(OslfEvidence *s, ProofNumbers *v) {
    if (!evidence_char(s,'[')) return false;
    if (!evidence_char(s,']')) {
        do {
            size_t x;
            if (!evidence_nat(s,&x)) return false;
            proof_append(v,x);
        } while (evidence_char(s,','));
        if (!evidence_char(s,']')) return false;
    }
    return true;
}

/* Only parse naturals. There are no trusted dimensions, pointers, commands,
 * substitutions, term strings or formulas in the decoding language. */
static bool read_proof(OslfEvidence *s, Proof *p, size_t *work) {
    Replay *r=p->reading;
    if (!literal_json(s,",\"proof\":{\"format\":\"oslf-proof/1\",\"work\":") ||
        !evidence_nat(s,work) || !*work ||
        !literal_json(s,",\"height\":") || !evidence_nat(s,&r->height) || r->height>1024 ||
        !literal_json(s,",\"walk\":") || !indices(s,&r->walk) ||
        !literal_json(s,",\"ranks\":") || !indices(s,&r->ranks)) return false;
    OslfEvidence cursor=*s;
    if (literal_json(&cursor,",\"bases\":")) {
        if (!indices(&cursor,&p->bases) || !p->bases.n) return false;
        *s=cursor;
    }
    cursor=*s;
    if (literal_json(&cursor,",\"selected\":true")) {
        r->selected=true;
        *s=cursor;
    }
    if (!literal_json(s,",\"nodes\":[")) return false;
    do {
        ProofRow row={.start=p->children.n};
        size_t claim;
        if (!evidence_char(s,'[') || !evidence_nat(s,&row.formula) || !row.formula ||
            !evidence_char(s,',') || !evidence_nat(s,&row.term) || !row.term ||
            !evidence_char(s,',') || !evidence_nat(s,&row.depth) ||
            !evidence_char(s,',') || !evidence_nat(s,&claim) || claim>YES) return false;
        row.answer=(Truth)claim;
        while (evidence_char(s,',')) {
            size_t child;
            if (!evidence_nat(s,&child) || child>=p->nrows) return false;
            proof_append(&p->children,child);
            ++row.count;
        }
        if (!evidence_char(s,']')) return false;
        proof_add(p,row);
    } while (evidence_char(s,','));
    return evidence_char(s,']');
}

static bool enter_claim(Graph *g, Formula *f, Node *n, size_t depth, Premises *previous) {
    if (g->failed) return false;
    Proof *p=g->proof;
    Premises *cursor=&p->reading->current;
    size_t i=p->nrows-1;
    if (cursor->row) {
        if (cursor->position==cursor->row->count) return fail(g,"missing proof premise");
        i=p->children.v[cursor->row->start+cursor->position++];
    }
    ProofRow *r=p->rows+i;
    proof_label(p,f,n);
    if (r->formula!=f->proof_id || r->term!=n->proof_id || r->depth!=depth)
        return fail(g,"wrong formula, subject or depth at proof premise");
    *previous=*cursor;
    *cursor=(Premises){.row=r};
    r->used=true;
    return true;
}

static Truth leave_claim(Graph *g, Premises previous, Truth conclusion) {
    Premises *cursor=&g->proof->reading->current;
    ProofRow *r=cursor->row;
    if (!g->failed && cursor->position!=r->count) fail(g,"extra proof premise");
    if (!g->failed && conclusion!=r->answer) fail(g,"proof rule does not derive its conclusion");
    *cursor=previous;
    return g->failed?OPEN:conclusion;
}

/* A reachability proof branches only at a real edge of the installed
 * theory. Refutation needs every branch, with a closed back edge or a
 * covered leaf. A loop with unsettled endpoint equality is still open. */
static Truth verify_reach(Graph *g, Formula *f, Node *n, Node *goal, Visit *seen, bool back, size_t depth) {
    Premises parent;
    if (!n || !goal || !enter_claim(g,f,n,depth,&parent)) return OPEN;
    Truth answer=term_equality(g,n,goal);
    if (answer==YES) return leave_claim(g,parent,YES);
    for (Visit *v=seen;v;v=v->prior)
        if (v->node==n) return leave_claim(g,parent,answer);
    if (!depth || !g->remaining) return leave_claim(g,parent,OPEN);
    --g->remaining;
    Listing *l=steps(g,n,back);
    if (!l->complete) answer=OPEN;
    Visit current={n,seen,g->opened,NULL};
    for (Edge *e=l->edges;e && !g->failed;e=e->next) {
        Truth child=verify_reach(g,f,e->target,goal,&current,back,depth-1);
        if (child==YES) { answer=YES; break; }
        if (child==OPEN) answer=OPEN;
    }
    return leave_claim(g,parent,answer);
}

/* Check one threshold by excluding undecided cases from the lower
 * bound and including them in the upper. For universal judgments the
 * counted objects are counterexamples. */
typedef struct { size_t certain, possible; } Bounds;

static bool add_case(Graph *g, Bounds *b, Node *item, Truth v, size_t count) {
    if (v!=NO) ++b->possible;
    if (v==YES && (count==1 || class_covered(g,item))) ++b->certain;
    return b->certain>=count;
}

static Truth verify_domain(Graph *g, Formula *f, Env *env, size_t depth, size_t stack) {
    Quantifier *binding=f->quantifier;
    bool all=same(f->op,"everyOf") || same(f->op,"forall");
    Formula *body=f->args[0];
    size_t count=binding?f->count:1;
    if (!count) return YES;
    const char *sort=queried_sort(g,f);
    if (!sort) return OPEN;
    if (!binding && plain(body,all?"dia":"box") && plain(body->args[0],all?"top":"bot") &&
        serial(&g->o->guest,sort,false)) {
        g->serial=sort;
        return truth(all);
    }
    DomainScan scan=domain_scan(g,sort);
    Bounds bounds={0};
    for (Node *x;(x=next_member(g,&scan));) {
        if (binding && x->normal && x->normal!=x) continue;
        if (binding && !g->remaining) return OPEN;
        if (count>1 && class_representative(g,x)!=x) continue;
        Node *outer=binding?binding->value:NULL;
        if (binding) binding->value=x;
        Truth result=evaluate(g,body,x,env,depth,stack+1);
        if (binding) binding->value=outer;
        if (add_case(g,&bounds,x,all?negate(result):result,count)) return truth(!all);
    }
    if (!scan.covered) return tree_basis(g,f,sort,env,depth,stack);
    return bounds.possible<count?truth(all):OPEN;
}

static Truth verify_modal(Graph *g, Formula *f, Node *n, Env *env, size_t depth, size_t stack) {
    bool all=f->universal;
    Truth enough=truth(!all), too_few=truth(all);
    if (!f->count) return enough;
    if (f->context) {
        Hole hole={f->hole,n,0};
        Quantifier *outer=g->parameters;
        g->parameters=f->scope;
        n=instance(g,read_term(g,f->context,NULL,NULL,&hole,false));
        g->parameters=outer;
        if (!n || hole.uses!=1) { fail(g,"invalid context in proof"); return OPEN; }
    }
    if (!possible_path(&g->o->guest,f->label) || plain(f->args[0],all?"top":"bot")) return too_few;
    if (!f->checked_point) {
        f->point=specified(g,f->args[0],!all,0);
        f->checked_point=!f->scope;
    }
    if ((f->point && f->count>1) || excluded_pair(g,f,n)) return too_few;
    if (!depth) {
        if (f->backward || !g->o->guest.simple_effects || !n->head || n->head->redex) return OPEN;
        g->terminal=n->head->name;
        return too_few;
    }
    /* Always reconstruct the listings. A submitted list with a last
     * transition removed cannot establish a box by marking itself complete. */
    Listing *list=steps(g,n,f->backward);
    if (!f->backward && f->point && f->count==1) seek_target(g,n,f->point);
    bool covered=list->complete || inverse_covered(g,f,n,list);
    Bounds bounds={0};
    for (Edge *e=list->edges;e && !g->failed;e=e->next) {
        Edge *earlier=list->edges;
        while (earlier!=e && earlier->target!=e->target) earlier=earlier->next;
        if (earlier!=e) continue;
        Truth admitted=NO;
        for (Edge *other=e;other;other=other->next) {
            if (other->target!=e->target) continue;
            Truth at=accepts_trace(g,&other->trace,f->label,f->backward);
            if (at==YES) { admitted=YES; break; }
            if (at==OPEN) admitted=OPEN;
        }
        if (admitted==NO) continue;
        Truth value=evaluate(g,f->args[0],e->target,env,depth-1,stack+1);
        if (all) value=negate(value);
        if (add_case(g,&bounds,e->target,both(admitted,value),f->count)) return enough;
    }
    if (covered) return bounds.possible<f->count?too_few:OPEN;
    if (!f->backward || f->count!=1 || g->failed) return OPEN;
    /* Incomplete inverse search can be settled by a checked forward
     * instance. Only a singleton point can exclude all alternatives. */
    if (f->point) {
        Truth v=forwards_to(g,f->point,n,f->label);
        return all?negate(v):v;
    }
    if (plain(f->args[0],all?"bot":"top") &&
        (identity_predecessor(g,n,f->label) || instance_predecessor(g,n,f->label))) return enough;
    if (forwards_to(g,n,n,f->label)==YES &&
        evaluate(g,f->args[0],n,env,depth-1,stack+1)==enough) return enough;
    return OPEN;
}

/* Check the cut of a reachability argument. A path names the edge of
 * every hop. Without such a path the visited terms must form a closed
 * region and every test in it must be settled. */
static Truth verify_reachable(Graph *g, Node *root, Formula *test, bool nu, size_t depth) {
    Replay *r=g->proof->reading;
    Discovery *first=discover(g,root,NULL,NULL,0), *last=first;
    size_t frontier=SIZE_MAX;
    for (Discovery *d=first;d && !g->failed;d=d->next) {
        if (!g->remaining) return OPEN;
        size_t k=d->distance;
        Node *n=d->node;
        Truth result=evaluate(g,test,n,NULL,depth-k,1);
        if (result==truth(!nu)) {
            if (r->walk.n!=k) return OPEN;
            for (Discovery *p=d;p->prior;p=p->prior)
                if (r->walk.v[p->distance-1]!=p->index) return OPEN;
            r->used_walk=true;
            g->path=d;
            g->shortest=k<=frontier;
            g->counterexample=nu;
            return result;
        }
        if (result==OPEN && k<frontier) frontier=k;
        if (k==depth) {
            if (g->o->guest.simple_effects && n->head && !n->head->redex) g->terminal=n->head->name;
            else if (k<frontier) frontier=k;
            continue;
        }
        if (!g->remaining) return OPEN;
        --g->remaining;
        Listing *l=steps(g,n,false);
        if (!l->complete && k+1<frontier) frontier=k+1;
        size_t i=0;
        for (Edge *e=l->edges;e;e=e->next,++i) if (!e->target->discovery) {
            last->next=discover(g,e->target,d,e,i);
            last=last->next;
        }
    }
    return frontier==SIZE_MAX?truth(nu):OPEN;
}

/* A supplied lasso may choose any real outgoing edge, including a
 * different one from the path finder. On a finite bad path the last
 * state must be a covered dead end and a move must be required. */
static bool verify_bad_path(Graph *g, Discovery *root, bool nu, bool require_move) {
    Replay *r=g->proof->reading;
    Discovery *p=root;
    for (size_t i=0;;++i) {
        Discovery *d=p->node->discovery;
        if (!d || d->stop!=NO) return false;
        if (d->seen) {
            if (i!=r->walk.n) return false;
            g->loop=d->seen;
            break;
        }
        d->seen=i+1;
        if (i==r->walk.n) {
            if (!require_move || !d->covered || d->children) return false;
            break;
        }
        size_t position=r->walk.v[i];
        if (position>=d->children) return false;
        Edge *e=d->node->forward.edges;
        for (size_t j=0;j<position;++j) e=e->next;
        Discovery *next=ce_alloc(&g->arena,sizeof(*next));
        *next=(Discovery){.node=e->target,.via=e,.index=position,.prior=p,.distance=i+1};
        p=next;
    }
    r->used_walk=true;
    g->path=p;
    g->counterexample=!nu;
    return true;
}

/* No fixed-point iteration is needed to check a ranking. Every
 * non-stopping state must have all its children at smaller ranks. */
static Truth verify_progress(Graph *g, Node *root, Formula *test, bool nu, bool require_move, size_t depth) {
    Replay *r=g->proof->reading;
    Discovery *first=discover(g,root,NULL,NULL,0), *last=first;
    size_t at=0;
    for (Discovery *d=first;d && !g->failed;d=d->next) {
        Node *n=d->node;
        if (r->ranks.n) {
            if (at>=r->ranks.n) return OPEN;
            d->rank=r->ranks.v[at++];
        }
        if (test) {
            Truth v=evaluate(g,test,n,NULL,depth-d->distance,1);
            d->stop=nu?negate(v):v;
            if (d->stop==YES) continue;
        }
        if (d->distance==depth) {
            if (g->o->guest.simple_effects && n->head && !n->head->redex) {
                d->covered=true;
                g->terminal=n->head->name;
            }
            continue;
        }
        if (!g->remaining) return OPEN;
        --g->remaining;
        Listing *l=steps(g,n,false);
        d->covered=l->complete;
        for (Edge *e=l->edges;e;e=e->next) {
            if (!g->remaining) return OPEN;
            --g->remaining;
            if (!e->target->discovery) {
                last->next=discover(g,e->target,d,e,d->children);
                last=last->next;
            }
            ++d->children;
        }
    }
    if (g->failed) return OPEN;
    if (!r->ranks.n) return verify_bad_path(g,first,nu,require_move)?truth(nu):OPEN;
    if (at!=r->ranks.n) return OPEN;
    for (Discovery *d=first;d;d=d->next) {
        if (d->stop==YES) continue;
        if (!d->covered || (require_move && !d->children)) return OPEN;
        if (d->children) for (Edge *e=d->node->forward.edges;e;e=e->next) {
            Discovery *child=e->target->discovery;
            if (!child || child->rank>=d->rank) return OPEN;
        }
    }
    g->ranked=first;
    g->require_move=require_move;
    r->used_ranks=true;
    return truth(!nu);
}

/* Follow the lexical binder, dropping any inner assumptions on a call
 * to an outer variable. Closing a loop is legal only at the same state
 * and object-binder depth. */
static Truth verify_fix(Graph *g, Formula *f, Node *n, Env *env, size_t depth, size_t stack) {
    Visit *seen=NULL;
    if (f->binder) {
        while (env && env->fix!=f->binder && !(f->binder->block && env->fix->block==f->binder->block))
            env=env->outer;
        if (!env) return OPEN;
        f=f->binder;
        seen=env->path;
        env=env->outer;
        for (Visit *p=seen;p;p=p->prior)
            if (p->node==n && p->opened==g->opened && p->coordinate==f)
                return truth(same(f->op,"nu"));
    } else if (!f->block) {
        Truth invariant=absent_invariant(g,f,n);
        if (invariant==OPEN) invariant=recurrence(g,f,n,depth);
        if (invariant!=OPEN) return invariant;
        if (!stack) {
            bool nu=same(f->op,"nu"), require_move;
            Formula *test=reach_test(f,nu);
            if (test) return verify_reachable(g,n,test,nu,depth);
            if (progress_test(f,nu,&test,&require_move))
                return verify_progress(g,n,test,nu,require_move,depth);
        }
    }
    Visit here={n,seen,g->opened,f};
    Env local={f,&here,env};
    return evaluate(g,f->args[0],n,&local,depth,stack+1);
}

/* Each recursive call here consumes one explicit premise. Structural
 * observations use the guest's own enumeration of constructor positions,
 * set coverings, sequence cuts and multiset partitions. */
static Truth verify_premises(Graph *g, Formula *f, Node *n, Env *env, size_t depth, size_t stack) {
    if (!g->remaining || stack>1024) return OPEN;
    --g->remaining;
    ++g->visits;
    const char *op=f->op;
    if (needs_presentation(g,f,n)) return OPEN;
    if (f->binder || same(op,"mu") || same(op,"nu")) return verify_fix(g,f,n,env,depth,stack);
    if (same(op,"value")) return read_value(g,f,n,env,depth,stack);
    if (same(op,"top") || same(op,"bot")) return truth(same(op,"top"));
    if (same(op,"not")) return negate(evaluate(g,f->args[0],n,env,depth,stack+1));
    if (same(op,"and") || same(op,"or")) {
        bool conjunction=same(op,"and");
        Truth left=evaluate(g,f->args[0],n,env,depth,stack+1);
        if (left==truth(!conjunction)) return left;
        Truth right=evaluate(g,f->args[1],n,env,depth,stack+1);
        return conjunction?both(left,right):either(left,right);
    }
    if (f->quantifier || same(op,"everyOf") || same(op,"someOf"))
        return verify_domain(g,f,env,depth,stack);
    if (modal(op)) return verify_modal(g,f,n,env,depth,stack);
    if (same(op,"reach")) {
        Truth value=NO;
        if (depth>1024) depth=1024;
        for (size_t i=0;i<f->n && !g->failed;++i) {
            Node *goal=instance(g,f->targets[i]);
            Truth arm=!stack && f->n==1 && !g->selected ?
                verify_reachable(g,n,reach_point(g,f),false,depth) :
                verify_reach(g,f,n,goal,NULL,false,depth);
            if (arm==OPEN && g->o->guest.inverse_complete)
                arm=verify_reach(g,f,goal,n,NULL,true,depth);
            value=either(value,arm);
        }
        return value;
    }
    if (same(op,"at")) return evaluate(g,f->args[0],instance(g,f->targets[0]),env,depth,stack+1);
    if (same(op,"as")) return same(f->name,family_sort(&g->o->guest,n->sort))?
        evaluate(g,f->args[0],n,env,depth,stack+1):NO;
    if (same(op,"rel") && !f->judgment) return relation_test(g,f);
    if (f->judgment) {
        Truth result=asks_judgment(g,f,n);
        return same(op,"notHolds")?negate(result):result;
    }
    if (same(op,"equal")) return term_equality(g,instance(g,f->targets[0]),instance(g,f->targets[1]));
    if (same(op,"is") || same(op,"isNot")) {
        Truth equal=term_equality(g,n,instance(g,f->targets[0]));
        return same(op,"is")?equal:negate(equal);
    }
    if (same(op,"typed") || same(op,"untyped")) {
        const char *sort=queried_sort(g,f);
        return sort?truth((!n->open && same(n->sort,sort))==same(op,"typed")):OPEN;
    }
    if (same(op,"inRelation") || same(op,"notInRelation")) return unary_relation(g,f,n);
    if (same(op,"built") || same(op,"everyBuilt")) return constructor_test(g,f,n,env,depth,stack);
    if (same(op,"bound") || same(op,"notBound")) {
        size_t index=f->object?g->opened-f->object->level:f->count;
        return truth((n->bound && n->index==index)==same(op,"bound"));
    }
    if (same(op,"body") || same(op,"everyBody")) {
        if (!n->lambda || (f->group && (!n->group || f->count!=n->index)))
            return truth(same(op,"everyBody"));
        size_t before=f->level;
        if (g->predicate_sort && !n->group) f->level=++g->opened;
        Truth v=evaluate(g,f->args[0],n->parts[0],env,depth,stack+1);
        if (g->predicate_sort && !n->group) --g->opened;
        f->level=before;
        return v;
    }
    return spatial(g,f,n,env,depth,stack);
}

static Truth verify_rule(Graph *g, Formula *f, Node *n, Env *env, size_t depth, size_t stack) {
    Truth result=verify_premises(g,f,n,env,depth,stack);
    return needs_presentation(g,f,n)?OPEN:result;
}

static Truth verify_claim(Graph *g, Formula *f, Node *n, Env *env, size_t depth, size_t stack) {
    Premises parent;
    if (!enter_claim(g,f,n,depth,&parent)) return OPEN;
    FixKey key={0};
    size_t claim=0;
    if (fix_candidate(f,env)) {
        Premises *where=&g->proof->reading->current;
        claim=(size_t)(where->row-g->proof->rows);
        Reuse *old=fixed_lookup(g,f,n,env,depth,true,claim,&key);
        if (old) {
            where->position=where->row->count;
            return leave_claim(g,parent,old->truth);
        }
    }
    Truth v=verify_rule(g,f,n,env,depth,stack);
    v=leave_claim(g,parent,v);
    if (key.use) fixed_remember(g,&key,v,claim);
    return v;
}

static Truth verify_induction(Graph *g, Node *n, Formula *f, Invariant *proof) {
    Theory *t=&g->o->guest;
    size_t h=g->proof->reading->height;
    if (!n->head || !t->simple_effects || t->collections || t->nequations || t->laws ||
        !(same(f->op,"mu") || same(f->op,"nu") || same(f->op,"reach")) ||
        h>prefix_height(g,(Prefix){n,1024})) return OPEN;
    bool *overlap=ce_alloc(&g->arena,t->nrules*sizeof(*overlap));
    Prefix *ports=ce_alloc(&g->arena,(t->ports+1)*sizeof(*ports));
    Prefix pattern={n,h};
    if (!closed_prefix(g,pattern,ports,overlap)) return OPEN;
    *proof=(Invariant){pattern,overlap};
    return uniform(g,pattern,f,0);
}

/* A collection literal can denote an operation at its result sort, or
 * the structural collection of its elements. An explicit application
 * fixes the operation. Only the outer literal changes its role. */
static bool fixed_element(Frame *f, CollectionPattern p) {
    GsltReader *o=f->o;
    if (p.rest) {
        Var *rest=lookup(f,name_of(o,p.rest));
        if (rest && rest->declared) return true;
    }
    for (size_t i=0;p.members && i<p.members->len;++i) {
        CeTree *term=child(child(p.members,i),0);
        if (call_pattern(o,term)) return true;
        if (tag(o,term,"PVar")) {
            const char *name=name_of(o,child(term,0));
            Var *v=lookup(f,name);
            if (v?v->declared:constructor(f->theory,name)!=NULL) return true;
        }
    }
    return false;
}

/* A type supplied by one concrete endpoint disambiguates a literal
 * at the other. Without an expected type a pair of literals must use
 * the same operation. A premise may change sorts in either direction. */
static const char *literal_hint(Frame *f, CeTree *literal, CeTree *other) {
    Collection k=collection_pattern(f->o,literal).kind;
    if (!k || (!call_pattern(f->o,other) && !tag(f->o,other,"PVar"))) return NULL;
    const char *name=name_of(f->o,child(other,0));
    Var *v=tag(f->o,other,"PVar")?lookup(f,name):NULL;
    Constructor *head=constructor(f->theory,name);
    const char *sort=v?v->sort:head?head->sort:NULL;
    if (!sort) return NULL;
    Theory *t=f->theory;
    if (head && head->telescope && head->telescope->result->form==INDEX_BUILTIN &&
        !prefix_count(head->telescope) && !head->arity) {
        Constructor *kind=collection_instance(f->o,t,head->telescope->result,NULL);
        if (kind && kind->kind==k) return kind->sort;
    }
    if (literal_at(t,f->block,k,sort)) return sort;
    /* A type can be determined even when the head is not. Preserve
     * the two named operations in that type, without inventing a
     * third, structural, reading at an unrelated type. */
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=t->terms+i;
        if (c->bare && c->kind==k && same(c->sort,sort) && sees_block(t,f->block,c->introduced))
            return sort;
    }
    return NULL;
}

typedef struct {
    Term left, right;
} TermPair;

typedef struct {
    Term *values;
    size_t count;
} TermChoices;

static Term collection_term(CeArena *a, Constructor *c, Term term) {
    term.text=ce_format(a,"(%s%s)",c->structural?c->name:quote(a,c->name),term.members);
    term.sort=c->sort;
    return term;
}

static TermChoices step_choices(Frame *f, Term term) {
    Theory *t=f->theory;
    CeArena *a=f->o->arena;
    Constructor *head=term.view?term.view->head:NULL;
    if (!term.members || !head || head->structural || !head->kind ||
        (!f->o->declared && t->laws)) return (TermChoices){0};
    TermChoices result={.values=ce_alloc(a,(t->nterms+1)*sizeof(Term))};
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=t->terms+i;
        if (c->kind!=head->kind || !same(c->element,head->element) ||
            !sees_block(t,f->block,c->introduced)) continue;
        result.values[result.count++]=collection_term(a,c,term);
    }
    Constructor *raw=structural_collection(f->o,t,head->kind,head->element,true);
    result.values[result.count++]=collection_term(a,raw,term);
    return result;
}

static bool structural_instances(Frame *f, Rule *r, Term left, Term right, TermPair **out, size_t *n) {
    GsltReader *o=f->o;
    Theory *t=f->theory;
    *n=1;
    *out=ce_alloc(o->arena,sizeof(TermPair));
    **out=(TermPair){left,right};
    if (!left.members && !right.members) return true;
    /* A step can take a collection to an element, or put an element in
     * a collection. Only the literal end changes its carrier. Neither
     * the typed member nor any guard changes sort with that choice. */
    if (!r->equation && (!left.members || !right.members)) {
        bool input=left.members!=NULL;
        Term literal=input?left:right;
        Constructor *head=literal.view?literal.view->head:NULL;
        if (!head || head->structural || (!o->declared && t->laws)) return true;
        CeTree *at=input?r->source:child(r->declaration,r->declaration->len-1);
        Var *other=input?right.variable:left.variable;
        if (!*literal.members && !other && !t->indexed && !f->readings->first) {
            /* With no element, remainder or expected carrier, the
             * literal has each structural sort. Prefer domains already
             * supplied by a visible carrier, then the remaining sorts
             * in declaration order. No named head was selected. */
            const char **elements=ce_alloc(o->arena,(t->nterms+t->nsorts)*sizeof(*elements));
            size_t count=0;
            for (size_t i=0;i<t->nterms+t->nsorts;++i) {
                const char *element;
                if (i<t->nterms) {
                    Constructor *c=t->terms+i;
                    if (c->kind!=head->kind || !sees_block(t,f->block,c->introduced)) continue;
                    element=c->element;
                } else element=t->sorts[i-t->nterms];
                size_t j=0;
                while (j<count && !same(element,elements[j])) ++j;
                if (j==count) elements[count++]=element;
            }
            if (!count) return false;
            *n=count;
            *out=ce_alloc(o->arena,count*sizeof(TermPair));
            r->forms=ce_alloc(o->arena,count*sizeof(*r->forms));
            r->nforms=count;
            for (size_t i=0;i<count;++i) {
                Constructor *raw=structural_collection(o,t,head->kind,elements[i],true);
                Term choice=collection_term(o->arena,raw,literal);
                (*out)[i]=input?(TermPair){choice,right}:(TermPair){left,choice};
                r->forms[i]=(RuleSorts){(*out)[i].left.sort,(*out)[i].right.sort,NULL};
            }
            if (input) { r->from=NULL; r->input=NULL; }
            else { r->to=NULL; r->output=NULL; }
            return true;
        }
        if (!fixed_element(f,collection_pattern(o,at)) || (other && other->pending_sort))
            return !o->declared;
        Constructor *raw=structural_collection(o,t,head->kind,head->element,true);
        Term alternate=collection_term(o->arena,raw,literal);
        *n=2;
        *out=ce_alloc(o->arena,2*sizeof(TermPair));
        (*out)[0]=(TermPair){left,right};
        (*out)[1]=input?(TermPair){alternate,right}:(TermPair){left,alternate};
        if (!o->declared) {
            r->forms=ce_alloc(o->arena,2*sizeof(*r->forms));
            r->nforms=2;
            r->forms[0]=(RuleSorts){r->from,r->to,r->name};
            r->forms[1]=(RuleSorts){(*out)[1].left.sort,(*out)[1].right.sort,NULL};
            r->structural=ce_alloc(o->arena,sizeof(*r->structural));
            r->structural->sort=raw->sort;
            if (left.view) r->structural->input=*left.view;
            if (right.view) r->structural->output=*right.view;
            (input?&r->structural->input:&r->structural->output)->head=raw;
        }
        return true;
    }
    if (!same(left.sort,right.sort) || left.variable || right.variable) return !o->declared;
    if (!left.members || !right.members) return true;
    Constructor *c=left.view?left.view->head:NULL;
    if (!c || !right.view || right.view->head!=c) return !o->declared;
    if (c->structural || (!o->declared && t->laws)) return true;
    bool fixed=t->nsorts==1 ||
        fixed_element(f,collection_pattern(o,r->source)) ||
        fixed_element(f,collection_pattern(o,child(r->declaration,r->declaration->len-1)));
    /* Two empty literals determine their kind, but no element sort. */
    if (!fixed && (*left.members || *right.members || r->conditional)) return !o->declared;
    size_t count=fixed?1:t->nsorts;
    *n=count+1;
    *out=ce_alloc(o->arena,*n*sizeof(TermPair));
    (*out)[fixed?0:count]=(TermPair){left,right};
    if (!o->declared) {
        r->forms=ce_alloc(o->arena,*n*sizeof(*r->forms));
        r->nforms=*n;
        r->forms[0]=(RuleSorts){r->from,r->to,r->name};
    }
    for (size_t i=0;i<count;++i) {
        Constructor *raw=structural_collection(o,t,c->kind,fixed?c->element:t->sorts[i],true);
        (*out)[i+fixed]=(TermPair){collection_term(o->arena,raw,left),collection_term(o->arena,raw,right)};
        if (o->declared) continue;
        r->forms[i+1]=(RuleSorts){raw->sort,raw->sort,NULL};
        if (fixed) {
            r->structural=ce_alloc(o->arena,sizeof(*r->structural));
            *r->structural=(StructuralForm){raw->sort,*left.view,*right.view};
            r->structural->input.head=r->structural->output.head=raw;
        } else {
            /* No single rigid head describes all structural readings. */
            r->input=r->output=NULL;
        }
    }
    return true;
}

/* A vector selects a fixed position after independent prefix variables.
 * A multiset or set selects one arbitrary member. The remainder is the
 * same capture on both sides and no other constraint may test it. */
static bool collection_frame(Frame *f, Rule *r, CeTree *right, CeTree *step) {
    GsltReader *o=f->o;
    Theory *t=f->theory;
    CollectionPattern a=collection_pattern(o,r->source), b=collection_pattern(o,right);
    if (!a.kind || a.kind!=b.kind || !a.rest || !b.rest || !a.members || !b.members ||
        !ce_tree_equal(o->grammar,a.rest,b.rest) || !a.members->len || a.members->len!=b.members->len ||
        (a.kind!=VECTOR && a.members->len!=1)) return false;
    /* A declaration can emit a frame for each named operation.
     * The observer keeps the authored conditional step when several
     * operations at the same sort could own its label. */
    CarrierChoice *choice=o->declared && f->readings?f->readings->root_choice:NULL;
    Constructor *c=choice?f->readings->endpoint:literal_at(t,f->block,a.kind,r->from);
    if (!c || (!o->declared && (a.kind==VECTOR || !same(c->element,c->sort)))) return false;
    size_t index=a.members->len-1;
    const char **names=ce_alloc(o->arena,(index+3)*sizeof(*names));
    names[0]=name_of(o,a.rest);
    for (size_t i=0;i<=index;++i) {
        CeTree *x=child(child(a.members,i),0), *y=child(child(b.members,i),0);
        if (!tag(o,x,"PVar") || !tag(o,y,"PVar")) return false;
        names[i+1]=name_of(o,child(x,0));
        if (!lookup(f,names[i+1])) return false;
        if (i<index) {
            if (!ce_tree_equal(o->grammar,x,y)) return false;
        } else {
            if (!ce_tree_equal(o->grammar,x,child(step,0)) || !ce_tree_equal(o->grammar,y,child(step,1)))
                return false;
            names[i+2]=name_of(o,child(y,0));
            Var *v=lookup(f,names[i+2]);
            if (v?(!same(v->sort,c->element) || v->formal):constructor(t,names[i+2])!=NULL) return false;
        }
    }
    for (size_t i=0;i<index+3;++i) for (size_t j=0;j<i;++j)
        if (same(names[i],names[j])) return false;
    /* An observer needs each step once. A compiled program keeps the
     * place of every derivation. */
    const char *place=a.kind==VECTOR?ce_format(o->arena,"%zu",index):o->declared || a.kind!=BAG?"each":"each once";
    r->text=ce_format(o->arena,"(context %s %s)\n",quote(o->arena,c->name),place);
    if (choice) {
        f->readings->emitted=true;
        if (choice->index) ++o->additional_frames;
    }
    if ((o->declared || !t->laws) && (!choice || choice->index+1==choice->count)) {
        bool fixed=fixed_element(f,a) || fixed_element(f,b);
        size_t count=fixed?1:t->nsorts;
        if (!o->declared) {
            r->forms=ce_alloc(o->arena,(count+1)*sizeof(*r->forms));
            r->forms[r->nforms++]=(RuleSorts){c->sort,c->sort,r->name};
        }
        for (size_t i=0;i<count;++i) {
            const char *element=fixed?c->element:t->sorts[i];
            const char *type=structural_sort(o->arena,t,a.kind,element);
            if (!o->declared) {
                Constructor *raw=structural_collection(o,t,a.kind,element,true);
                raw->each=true;
                r->forms[r->nforms++]=(RuleSorts){type,type,NULL};
            }
            r->text=ce_format(o->arena,"%s(context %s %s)\n",r->text,type,a.kind==VECTOR?place:"each");
            ++o->additional_frames;
        }
    }
    c->each=a.kind!=VECTOR;
    r->context=true;
    r->owner=c;
    r->slot=index;
    r->to=r->from;
    return true;
}
